/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleEnd.Slice3
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleEnd.Keep
/-!
# `CycleEnd.Guarded`: the guarded functions of `__CycleEnd` under `PmeOff` (D2278(3), piece 3)

`GAg p := GuardedRequires PmeOff cycReads p`. `gbind` composes an agreeing head that keeps `EDECR`
(`KeepE`) with a guarded continuation; `gbind_false` passes a test that answers `false` under
`PmeOff`; `gbind_head` puts agreeing continuations after a guarded head. `haltTest_false`: the halt
test of `CheckForPMUOverflow` reads `EDECR.PME` after `HaltingAllowed`, which keeps `EDECR`, so it
answers `false` under `PmeOff`, and `Halt` is never run (`checkForPMUOverflow_g`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.CycleEnd
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
@[expose] public section

/-- `GAg p`: `p` agrees over `cycReads` under `PmeOff`. -/
abbrev GAg {α : Type} (p : SailM α) : Prop := GuardedRequires PmeOff cycReads p

theorem pmeOff_keep {α : Type} {p : SailM α} (hk : KeepE p) {s : State} (g : PmeOff s) :
    PmeOff (stateOf (p s)) := by
  have e := (keepE_iff p).1 hk s
  unfold PmeOff at g ⊢
  unfold edecrP at e
  rw [e]; exact g

/-- Bind: an agreeing, `EDECR`-keeping head before a guarded continuation. -/
theorem gbind {α β : Type} {p : SailM α} {f : α → SailM β} (hp : CycAg p) (hk : KeepE p)
    (hf : ∀ a, GAg (f a)) : GAg (p >>= f) := by
  intro V mem s t g agree rel
  have r := actionRequires_run hp mem s t agree rel
  have gs := pmeOff_keep hk g
  change ResRel V SameNonRegs (EStateM.bind p f s) (EStateM.bind p f t)
  unfold EStateM.bind
  cases hps : p s with
  | ok a s' =>
    cases hpt : p t with
    | ok b t' =>
      rw [hps, hpt] at r
      obtain ⟨rfl, ag, sm⟩ := r
      rw [hps] at gs
      exact hf a V mem s' t' gs ag sm
    | error e t' => rw [hps, hpt] at r; exact r.elim
  | error e s' =>
    cases hpt : p t with
    | ok b t' => rw [hps, hpt] at r; exact r.elim
    | error e' t' => rw [hps, hpt] at r; exact r

/-- Bind on a test that answers `false` under `PmeOff`. -/
theorem gbind_false {β : Type} {p : SailM Bool} {f : Bool → SailM β} (hp : CycAg p)
    (hval : ∀ s, PmeOff s → ∀ a s', p s = .ok a s' → a = false) (hf : CycAg (f false)) :
    GAg (p >>= f) := by
  intro V mem s t g agree rel
  have r := actionRequires_run hp mem s t agree rel
  change ResRel V SameNonRegs (EStateM.bind p f s) (EStateM.bind p f t)
  unfold EStateM.bind
  cases hps : p s with
  | ok a s' =>
    cases hpt : p t with
    | ok b t' =>
      rw [hps, hpt] at r
      obtain ⟨rfl, ag, sm⟩ := r
      obtain rfl := hval s g a s' hps
      exact actionRequires_run hf mem s' t' ag sm
    | error e t' => rw [hps, hpt] at r; exact r.elim
  | error e s' =>
    cases hpt : p t with
    | ok b t' => rw [hps, hpt] at r; exact r.elim
    | error e' t' => rw [hps, hpt] at r; exact r

/-- Bind: a guarded head before agreeing continuations. -/
theorem gbind_head {α β : Type} {p : SailM α} {f : α → SailM β} (hp : GAg p)
    (hf : ∀ a, CycAg (f a)) : GAg (p >>= f) := by
  intro V mem s t g agree rel
  have r := hp V mem s t g agree rel
  change ResRel V SameNonRegs (EStateM.bind p f s) (EStateM.bind p f t)
  unfold EStateM.bind
  cases hps : p s with
  | ok a s' =>
    cases hpt : p t with
    | ok b t' =>
      rw [hps, hpt] at r
      obtain ⟨rfl, ag, sm⟩ := r
      exact actionRequires_run (hf a) mem s' t' ag sm
    | error e t' => rw [hps, hpt] at r; exact r.elim
  | error e s' =>
    cases hpt : p t with
    | ok b t' => rw [hps, hpt] at r; exact r.elim
    | error e' t' => rw [hps, hpt] at r; exact r

/-- Under `PmeOff`, the PMU-overflow halt test of `CheckForPMUOverflow` answers `false`: the test
reads `EDECR.PME` after `HaltingAllowed`, which keeps `EDECR`. -/
theorem haltTest_false (s : State) (g : PmeOff s) (a : Bool) (s' : State)
    (h : (do
      let d ← HaltingAllowed ()
      if d = true then do
          let w ← readReg Register.EDECR
          pure (_get_EDECR_Type_PME w == 1#1)
        else pure false : SailM Bool) s = .ok a s') : a = false := by
  have hk := (keepE_iff _).1 (KeepAuto.ArmFull.Functions.HaltingAllowed ()) s
  simp only [bind, EStateM.bind] at h
  cases hh : HaltingAllowed () s with
  | error e u => rw [hh] at h; cases h
  | ok d u =>
    rw [hh] at h hk
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] at h
      cases h; rfl
    · simp only [↓reduceIte, readReg, pure] at h
      unfold stateOf edecrP at hk
      unfold PmeOff at g
      cases h
      rw [hk, g]; rfl

/-- **P3**: `CheckForPMUOverflow ()` agrees over `cycReads` under `PmeOff`: the halt branch is not
taken, and every other step is an agreeing callee. -/
theorem checkForPMUOverflow_g : GAg (CheckForPMUOverflow ()) := by
  unfold CheckForPMUOverflow
  dsimp only
  refine gbind (Auto.ArmFull.Functions.PMUOverflowCondition _ _ _ _ _ _ _)
    (KeepAuto.ArmFull.Functions.PMUOverflowCondition _ _ _ _ _ _ _) (fun pmuirq => ?_)
  refine gbind (Auto.ArmFull.Functions.SetInterruptRequestLevel _ _)
    (KeepAuto.ArmFull.Functions.SetInterruptRequestLevel _ _) (fun _ => ?_)
  refine gbind (by cyc_step) (by keep_step) (fun w2 => ?_)
  cases w2
  · rw [ite_eq_right Bool.false_ne_true]
    exact GuardedRequires.of_requires (by cyc_step)
  · rw [ite_eq_left rfl]
    refine gbind_head ?_ (fun _ => by cyc_step)
    cases pmuirq
    · rw [ite_eq_right Bool.false_ne_true]
      refine gbind_false (by cyc_step) (fun s _ a s' h => ?_) (by
        rw [ite_eq_right Bool.false_ne_true]; exact cycClosed.pure ())
      simp only [bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte] at h
      cases h; rfl
    · rw [ite_eq_left rfl]
      exact gbind_false (by cyc_step) (fun s g a s' h => haltTest_false s g a s' h) (by
        rw [ite_eq_right Bool.false_ne_true]; exact cycClosed.pure ())

/-- A test on a value, not on the state. -/
theorem gite {α : Type} (c : Prop) [Decidable c] {p q : SailM α} (hp : GAg p) (hq : GAg q) :
    GAg (if c then p else q) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hp
  · rw [ite_eq_right h]; exact hq

/-- One guarded sequencing step: an agreeing, `EDECR`-keeping head. -/
macro "g_head" : tactic =>
  `(tactic| refine gbind (by cyc_step) (by keep_step) (fun _ => ?_))

/-- **P4**: `AArch64_PMUCycle ()` agrees over `cycReads` under `PmeOff`. Every head before
`CheckForPMUOverflow` (the PMU-enable test, `HavePMUv3`, `PMUEvent`, `GetNumEventCounters`, the
event-counter loop, `AArch64_IncrementCycleCounter`) agrees and keeps `EDECR`. -/
theorem aarch64_PMUCycle_g : GAg (AArch64_PMUCycle ()) := by
  unfold AArch64_PMUCycle
  dsimp only
  g_head
  refine gite _ (GuardedRequires.of_requires (by cyc_step)) ?_
  g_head
  refine gite _ (GuardedRequires.of_requires (cycClosed.pure ())) ?_
  g_head
  g_head
  refine gite _ ?_ ?_
  · g_head
    g_head
    exact checkForPMUOverflow_g
  · g_head
    exact checkForPMUOverflow_g

/-- **P4**: `AArch32_PMUCycle ()` agrees over `cycReads` under `PmeOff`: as `AArch64_PMUCycle`, with
the `AArch32` counters, or `AArch64_PMUCycle ()` when `AArch64` is implemented. -/
theorem aarch32_PMUCycle_g : GAg (AArch32_PMUCycle ()) := by
  unfold AArch32_PMUCycle
  dsimp only
  g_head
  refine gite _ (GuardedRequires.of_requires (by cyc_step)) ?_
  g_head
  refine gite _ aarch64_PMUCycle_g ?_
  g_head
  refine gite _ (GuardedRequires.of_requires (cycClosed.pure ())) ?_
  g_head
  g_head
  refine gite _ ?_ ?_
  · g_head
    g_head
    exact checkForPMUOverflow_g
  · g_head
    exact checkForPMUOverflow_g

/-- **D2278(3)**: `__CycleEnd ()` under `PmeOff` is a function of `cycReads` (`Statement`). -/
theorem cycleEnd_g : GAg (__CycleEnd ()) := by
  unfold __CycleEnd
  dsimp only
  g_head
  g_head
  g_head
  exact gite _ (gbind_head aarch32_PMUCycle_g (fun _ => by cyc_step))
    (gbind_head aarch64_PMUCycle_g (fun _ => by cyc_step))

theorem statement : Statement := cycleEnd_g

theorem obsStatement : ObsStatement := obsStatement_of_statement statement

theorem obsPubStatement : ObsPubStatement := obsPubStatement_of_statement statement

end
end IsaWitness.Std.Debug.CycleEnd
