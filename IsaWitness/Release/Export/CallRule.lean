/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CallDecompose

/-!
# [X] callRule: a contracted call as one macro step (runtime-premise plan §3, S2.3)

Generic over the state type and the step relation. At a state `s` at a contracted `BL` whose
callee satisfies contract `C`:
* **safety** (`callRule_safe`, reviewer-3 R-E): EVERY macro step from `s` ends terminal, or returns
  to `pc + 4` with the WHOLE `ReturnFacts` of `C` (post, `Preserved`, `tpidr`, the content frame
  and the permission confinement), relative to the callee entry state `u` the `BL` step reached;
* **progress** (`callRule_progress`, from `SatisfiesLive`): some macro step from `s` exists.
`callRule` packages both.

What the caller supplies about its `BL` step (`BlEntry`): every step from `s` reaches a callee entry
of `C` (pc = target, X30 = pc + 4, SP aligned, the reservation, the pre) and keeps SP. That is a
fact of the caller's step relation and its own invariant at `s` (the arguments it set up).
-/

set_option autoImplicit false
namespace IsaWitness.Release.Export.CallRule
open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.CallDecompose

@[expose] public section

/-- The caller's `BL` step from `s` enters contract `C` for `target` with ghost state `g`: every
step from `s` reaches a state that meets `CallEntry` with return address `pc + 4`, and keeps SP. -/
def BlEntry {St σ : Type} (step : St → St → Prop) (proj : St → CallView)
    (Resv : CallView → Nat → Prop) (target : VA) (C : CallContract σ) (g : σ) (s : St) : Prop :=
  ∀ u, step s u → CallEntry proj Resv target C u ((proj s).pc + 4) g ∧ (proj u).sp = (proj s).sp

/-- With the callee entry `u` keeping the `BL` state's SP, the macro step's end test `CallEnd s`
is the contract's stop test `CallStop u (pc + 4)`. -/
theorem callEnd_iff_callStop {St : Type} (proj : St → CallView) (Terminal : St → Prop) {s u : St}
    (hsp : (proj u).sp = (proj s).sp) (t : St) :
    CallEnd proj Terminal s t ↔ CallStop proj Terminal u ((proj s).pc + 4) t := by
  unfold CallEnd CallStop Returned
  rw [hsp]

/-- **callRule, safety half** (R-E): every macro step from a contracted `BL` ends terminal, or
returns to `pc + 4` meeting `C`'s whole `ReturnFacts` from the callee entry `u`. -/
theorem callRule_safe {St σ : Type} {step own : St → St → Prop} {proj : St → CallView}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallView → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContract σ)} {target : VA}
    {C : CallContract σ} {g : σ} {s : St}
    (hS : Satisfies step own proj content KW Resv Terminal target C)
    (hbl : AtContractedBl proj calls s) (hent : BlEntry step proj Resv target C g s) :
    ∀ t, StepWithCalls step proj Terminal calls s t →
      Terminal t ∨ ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ ReturnFacts proj content KW C u g t) := by
  intro t hst
  rcases hst with ⟨hnb, _⟩ | ⟨_, u, hsu, hrest⟩
  · exact absurd hbl hnb
  obtain ⟨hE, hsp⟩ := hent u hsu
  have hiff := callEnd_iff_callStop proj Terminal hsp
  obtain ⟨m, hrun, hstop⟩ : ∃ m, RunUntil step (CallStop proj Terminal u ((proj s).pc + 4)) m u t ∧
      CallStop proj Terminal u ((proj s).pc + 4) t := by
    rcases hrest with ⟨hend, rfl⟩ | ⟨_, m, hr, hend⟩
    · exact ⟨0, .zero _, (hiff _).mp hend⟩
    · exact ⟨m, runUntil_mono (fun x h => (hiff x).mpr h) hr, (hiff _).mp hend⟩
  rcases hstop with hR | hT
  · rcases hS.1 u _ g hE m t hrun with hT | hnR | hRF
    · exact Or.inl hT
    · exact absurd hR hnR
    · exact Or.inr ⟨hR.1, u, hsu, hRF⟩
  · exact Or.inl hT

/-- From liveness: every state reached before the first stop leads to a stop (by the rank). -/
theorem live_reaches {St σ : Type} {step own : St → St → Prop} {proj : St → CallView}
    {Resv : CallView → Nat → Prop} {Terminal : St → Prop} {entry : VA} {C : CallContract σ}
    {s : St} {ret : VA} {g : σ} (hL : SatisfiesLive step own proj Resv Terminal entry C)
    (hE : CallEntry proj Resv entry C s ret g) :
    ∀ u, ReachedBefore step proj Terminal s ret u →
      ∃ m t, RunUntil step (CallStop proj Terminal s ret) m s t ∧
        CallStop proj Terminal s ret t := by
  obtain ⟨hown, rank, hr⟩ := hL
  suffices H : ∀ r u, rank u = r → ReachedBefore step proj Terminal s ret u →
      ∃ m t, RunUntil step (CallStop proj Terminal s ret) m s t ∧
        CallStop proj Terminal s ret t from fun u => H _ u rfl
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro u hru ⟨n, hrun, hns⟩
  obtain ⟨⟨u', hu'⟩, hdec, _⟩ := hr s ret g u hE ⟨n, hrun, hns⟩
  have hrun' := runUntil_snoc hrun (fun _ => hns) (hown _ _ hu')
  by_cases hs' : CallStop proj Terminal s ret u'
  · exact ⟨n + 1, u', hrun', hs'⟩
  · rcases hdec u' hu' with hstop | hlt
    · exact absurd hstop hs'
    · exact ih (rank u') (hru ▸ hlt) u' rfl ⟨n + 1, hrun', hs'⟩

/-- **callRule, progress half** (from `SatisfiesLive`): if the `BL` step exists, a whole macro step
from `s` exists. -/
theorem callRule_progress {St σ : Type} {step own : St → St → Prop} {proj : St → CallView}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallView → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContract σ)} {target : VA}
    {C : CallContract σ} {g : σ} {s : St}
    (hS : Satisfies step own proj content KW Resv Terminal target C)
    (hbl : AtContractedBl proj calls s) (hent : BlEntry step proj Resv target C g s)
    (hex : ∃ u, step s u) :
    ∃ t, StepWithCalls step proj Terminal calls s t := by
  obtain ⟨u, hsu⟩ := hex
  obtain ⟨hE, hsp⟩ := hent u hsu
  have hiff := callEnd_iff_callStop proj Terminal hsp
  by_cases hend : CallEnd proj Terminal s u
  · exact ⟨u, Or.inr ⟨hbl, u, hsu, Or.inl ⟨hend, rfl⟩⟩⟩
  · have hns : ¬ CallStop proj Terminal u ((proj s).pc + 4) u := fun h => hend ((hiff u).mpr h)
    obtain ⟨m, t, hr, ht⟩ := live_reaches hS.2 hE u ⟨0, .zero u, hns⟩
    exact ⟨t, Or.inr ⟨hbl, u, hsu,
      Or.inr ⟨hend, m, runUntil_mono (fun x h => (hiff x).mp h) hr, (hiff t).mpr ht⟩⟩⟩

/-- **callRule** (design §3): at a contracted `BL` whose callee satisfies `C`, a macro step exists
(when the `BL` step does), and every macro step ends terminal or returns to `pc + 4` with `C`'s
whole `ReturnFacts` from the callee entry. -/
theorem callRule {St σ : Type} {step own : St → St → Prop} {proj : St → CallView}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallView → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContract σ)} {target : VA}
    {C : CallContract σ} {g : σ} {s : St}
    (hS : Satisfies step own proj content KW Resv Terminal target C)
    (hbl : AtContractedBl proj calls s) (hent : BlEntry step proj Resv target C g s)
    (hex : ∃ u, step s u) :
    (∃ t, StepWithCalls step proj Terminal calls s t) ∧
    ∀ t, StepWithCalls step proj Terminal calls s t →
      Terminal t ∨ ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ ReturnFacts proj content KW C u g t) :=
  ⟨callRule_progress hS hbl hent hex, callRule_safe hS hbl hent⟩

end

end IsaWitness.Release.Export.CallRule
