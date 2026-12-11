/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseBtiOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Std.Model.BtiStep

import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

/-- Carry readiness from a routed decoder body through the actual end-of-decode
guard and the no-SEE branch of the A64 dispatcher. The guard's taken branch
uses the GB10 epilogue proof at its actual final state. -/
theorem gb10_cycleOutcome_of_bti_at {F real : Type} [SailReal real] {form : Form} {I : State → Prop}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (off : Debug.Off s)
    (decoded :
      let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (seeReady : CycleExecReady {s with regs := Register.SEE.set form.seeIndex s.regs})
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      NoSee (body x after) ∧ CycleOutcomeReady I CycleEpilogueReady (body x after)) :
    CycleOutcomeReady I CycleEpilogueReady
      ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let afterSee : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  let after := BtiStep.bumpsState sites afterSee
  have regs : after.regs = afterSee.regs := BtiStep.bumpsState_regs _ _
  have readyAfter : CycleExecReady after := by
    obtain ⟨step, security⟩ := (cycleExecReady_iff _).1 seeReady
    exact (cycleExecReady_iff _).2 ⟨CycleReads.stepReady_same_regs regs step, regs.symm ▸ security⟩
  have ctx := ((cycleExecReady_iff _).1 readyAfter).1
  have latchAfter : ThisInstrA64 after.regs := by
    rw [regs]
    exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have chipAfter : MatchesChipFull gb10 after.regs := by
    rw [regs]
    exact matched
  have guard := gb10_systemEndOfDecode_outcomes after ctx.user (haltedAt_of_off ctx.off)
    (catchQuiet_of_off after after ctx.off (same_refl' after)) latchAfter chipAfter
  rcases guard with normal | ⟨t, taken⟩
  · have routed : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s = body x after := by
      rw [decoded, EStateM.bind, normal]
    rw [decodeExecute_eq_of_noSee _ _ off (routed.symm ▸ ordinary.1), routed]
    exact ordinary.2
  · have routed : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t := by
      rw [decoded, EStateM.bind, taken]
    have noSee : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
      rw [routed]
      rfl
    have eod := gb10_systemEndOfDecode_ready (Extra := fun _ => True) after readyAfter True.intro latchAfter chipAfter
    rw [decodeExecute_eq_of_noSee _ _ off noSee, routed]
    simpa only [taken, CycleOutcomeReady, IsExceptionTaken, ite_true] using eod

/-- Use the generated dispatch equation of a form with a single SEE ceiling. -/
theorem gb10_cycleOutcome_of_bti {F real : Type} [SailReal real] {form : Form} {I : State → Prop}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (x : F) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (seeReady : CycleExecReady {s with regs := Register.SEE.set form.seeIndex s.regs})
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      NoSee (body x after) ∧ CycleOutcomeReady I CycleEpilogueReady (body x after)) :
    CycleOutcomeReady I CycleEpilogueReady
      ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) :=
  gb10_cycleOutcome_of_bti_at x s off
    (dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)) latch matched seeReady ordinary

end IsaWitness.Chip.GB10
end
