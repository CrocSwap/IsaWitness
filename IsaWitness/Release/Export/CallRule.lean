/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CallDecompose

/-!
# [X] callRule: a contracted call as one macro step (runtime-premise plan §3, S2.3; v2)

Generic over the state type and the step relation, over the v2 interface (`CallContractV2`). At a
state `s` whose `BL` targets `target`, contracted with `C`:
* **safety** (`callRule_safe`, reviewer-3 R-E): every macro step from `s` is an ORDINARY step (one
  that does not execute the `BL`, e.g. an interrupt that resumes `s`: the caller covers it with its
  own step facts), or ends terminal, or returns to `pc + 4` with the WHOLE `ReturnFactsW` of `C`
  (post, `Preserved`, `tpidr`, content frame, read/write/execute confinement), relative to the
  callee entry `u` the BL-executing step reached;
* **progress** (`callRule_progress`, from `SatisfiesLiveW`): if a BL-executing step exists, a whole
  call macro step exists.

What the caller supplies (`BlEntryW`): every BL-EXECUTING step from `s` (one reaching PC =
`target`) reaches a callee entry of `C` (X30 = pc + 4, SP aligned, the reservation, the pre) and
keeps SP (reviewer-3 R2: stutters are not owed this).
-/

set_option autoImplicit false
namespace IsaWitness.Release.Export.CallRule
open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.CallDecompose

@[expose] public section

/-- Every BL-executing step from `s` enters contract `C` for `target` with ghost state `g`. -/
def BlEntryW {St σ : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (Resv : CallViewW → Nat → Prop) (target : VA) (C : CallContractW σ) (g : σ) (s : St) : Prop :=
  ∀ u, step s u → (proj u).pc = target →
    CallEntryW proj Resv target C u ((proj s).pc + 4) g ∧ (proj u).sp = (proj s).sp

/-- With the callee entry `u` keeping SP, `CallEndW s` is the contract's `CallStopW u (pc + 4)`. -/
theorem callEnd_iff_callStop {St : Type} (proj : St → CallViewW) (Terminal : St → Prop)
    {s u : St} (hsp : (proj u).sp = (proj s).sp) (t : St) :
    CallEndW proj Terminal s t ↔ CallStopW proj Terminal u ((proj s).pc + 4) t := by
  unfold CallEndW CallStopW ReturnedW
  rw [hsp]

/-- A BL-executing step from `s` reaches `target`. -/
theorem blStep_pc {St : Type} {proj : St → CallViewW}
    {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA} {s u : St}
    (htgt : blTarget (proj s).toCallView = some target) (h : BlStepW proj calls s u) :
    (proj u).pc = target := by
  obtain ⟨tgt, _, ht, _, hpc⟩ := h
  rw [htgt] at ht
  cases ht
  exact hpc

/-- **callRule, safety half** (R-E). Needs only the contract's SAFETY. -/
theorem callRule_safe {St σ : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA}
    {C : CallContractW σ} {g : σ} {s : St}
    (hS : SatisfiesSafeW step proj content KW Resv Terminal target C)
    (htgt : blTarget (proj s).toCallView = some target)
    (hent : BlEntryW step proj Resv target C g s) :
    ∀ t, StepWithCallsW step proj Terminal calls s t →
      (step s t ∧ ¬ BlStepW proj calls s t) ∨ Terminal t ∨
      ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ BlStepW proj calls s u ∧ ReturnFactsW proj content KW C u g t) := by
  intro t hst
  rcases hst with hord | ⟨u, hsu, hbl, hrest⟩
  · exact Or.inl hord
  obtain ⟨hE, hsp⟩ := hent u hsu (blStep_pc htgt hbl)
  have hiff := callEnd_iff_callStop proj Terminal hsp
  obtain ⟨m, hrun, hstop⟩ : ∃ m,
      RunUntil step (CallStopW proj Terminal u ((proj s).pc + 4)) m u t ∧
      CallStopW proj Terminal u ((proj s).pc + 4) t := by
    rcases hrest with ⟨hend, rfl⟩ | ⟨_, m, hr, hend⟩
    · exact ⟨0, .zero _, (hiff _).mp hend⟩
    · exact ⟨m, runUntil_mono (fun x h => (hiff x).mpr h) hr, (hiff _).mp hend⟩
  rcases hstop with hR | hT
  · rcases hS u _ g hE m t hrun with hT | hnR | hRF
    · exact Or.inr (Or.inl hT)
    · exact absurd hR hnR
    · exact Or.inr (Or.inr ⟨hR.1, u, hsu, hbl, hRF⟩)
  · exact Or.inr (Or.inl hT)

/-- From liveness: every state reached before the first stop leads to a stop (by the rank). -/
theorem live_reaches {St σ : Type} {step own : St → St → Prop} {proj : St → CallViewW}
    {Resv : CallViewW → Nat → Prop} {Terminal : St → Prop} {entry : VA} {C : CallContractW σ}
    {s : St} {ret : VA} {g : σ} (hL : SatisfiesLiveW step own proj Resv Terminal entry C)
    (hE : CallEntryW proj Resv entry C s ret g) :
    ∀ u, ReachedBeforeW step proj Terminal s ret u →
      ∃ m t, RunUntil step (CallStopW proj Terminal s ret) m s t ∧
        CallStopW proj Terminal s ret t := by
  obtain ⟨hown, rank, hr⟩ := hL
  suffices H : ∀ r u, rank u = r → ReachedBeforeW step proj Terminal s ret u →
      ∃ m t, RunUntil step (CallStopW proj Terminal s ret) m s t ∧
        CallStopW proj Terminal s ret t from fun u => H _ u rfl
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro u hru ⟨n, hrun, hns⟩
  obtain ⟨⟨u', hu'⟩, hdec, _⟩ := hr s ret g u hE ⟨n, hrun, hns⟩
  have hrun' := runUntil_snoc hrun (fun _ => hns) (hown _ _ hu')
  by_cases hs' : CallStopW proj Terminal s ret u'
  · exact ⟨n + 1, u', hrun', hs'⟩
  · rcases hdec u' hu' with hstop | hlt
    · exact absurd hstop hs'
    · exact ih (rank u') (hru ▸ hlt) u' rfl ⟨n + 1, hrun', hs'⟩

/-- **callRule, progress half**: if a BL-executing step exists, a whole call macro step exists. -/
theorem callRule_progress {St σ : Type} {step own : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA}
    {C : CallContractW σ} {g : σ} {s : St}
    (hS : SatisfiesW step own proj content KW Resv Terminal target C)
    (htgt : blTarget (proj s).toCallView = some target) (hmem : (target, ⟨σ, C⟩) ∈ calls)
    (hent : BlEntryW step proj Resv target C g s)
    (hex : ∃ u, step s u ∧ (proj u).pc = target) :
    ∃ t, StepWithCallsW step proj Terminal calls s t ∧ CallEndW proj Terminal s t := by
  obtain ⟨u, hsu, hpc⟩ := hex
  obtain ⟨hE, hsp⟩ := hent u hsu hpc
  have hbl : BlStepW proj calls s u := ⟨target, _, htgt, hmem, hpc⟩
  have hiff := callEnd_iff_callStop proj Terminal hsp
  by_cases hend : CallEndW proj Terminal s u
  · exact ⟨u, Or.inr ⟨u, hsu, hbl, Or.inl ⟨hend, rfl⟩⟩, hend⟩
  · have hns : ¬ CallStopW proj Terminal u ((proj s).pc + 4) u := fun h => hend ((hiff u).mpr h)
    obtain ⟨m, t, hr, ht⟩ := live_reaches hS.2 hE u ⟨0, .zero u, hns⟩
    exact ⟨t, Or.inr ⟨u, hsu, hbl,
      Or.inr ⟨hend, m, runUntil_mono (fun x h => (hiff x).mp h) hr, (hiff t).mpr ht⟩⟩,
      (hiff t).mpr ht⟩

/-- **callRule** (design §3, v2): progress and the whole safety conclusion. -/
theorem callRule {St σ : Type} {step own : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA}
    {C : CallContractW σ} {g : σ} {s : St}
    (hS : SatisfiesW step own proj content KW Resv Terminal target C)
    (htgt : blTarget (proj s).toCallView = some target) (hmem : (target, ⟨σ, C⟩) ∈ calls)
    (hent : BlEntryW step proj Resv target C g s)
    (hex : ∃ u, step s u ∧ (proj u).pc = target) :
    (∃ t, StepWithCallsW step proj Terminal calls s t ∧ CallEndW proj Terminal s t) ∧
    ∀ t, StepWithCallsW step proj Terminal calls s t →
      (step s t ∧ ¬ BlStepW proj calls s t) ∨ Terminal t ∨
      ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ BlStepW proj calls s u ∧ ReturnFactsW proj content KW C u g t) :=
  ⟨callRule_progress hS htgt hmem hent hex, callRule_safe hS.1 htgt hent⟩

end

end IsaWitness.Release.Export.CallRule
