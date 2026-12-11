/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpProgramOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpUnpackRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpCompareFinish
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpEffectOutcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpBtt
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpEffectNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000


variable {P : Regs → Prop}

theorem compareFinish_outcome (sample : Option Bool) (value : BitVec 4) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (Compare.finish sample value).run s := by
  obtain ⟨t, actual, next⟩ := compareFinish_ready sample value s phase
  exact cycleDecodeOutcome_of_ok actual next

theorem compareCalculate_outcome {real : Type} [SailReal real] (fmt : Format) (n m : Fin 32)
    (compareZero signalAll : Bool) (sample : Option Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) (edges : FpOutcomeEdges P) (scope : P s.regs) :
    DecoderOutcome (Compare.calculate (real := real) fmt n m compareZero signalAll sample).run s := by
  let value := Compare.value (real := real) fmt (SimdReg.readV n fmt.bits s.regs)
    (Compare.operand fmt m compareZero s.regs) signalAll (fpcrAt s.regs)
  have runEq : (Compare.calculate (real := real) fmt n m compareZero signalAll sample).run s =
      (value.lower (Compare.finish sample)).run s := by
    simp only [Compare.calculate, Prog.run_peek, value]
  exact decoderOutcome_of_eq runEq (Effects.lower_outcome value _ s cfg phase edges scope (compareValue_safe _ _ _ _ _)
    (fun flags t _ phaseT => compareFinish_outcome sample flags t phaseT))

theorem compareProgram_outcome {real : Type} [SailReal real] (select : Compare.Selection)
    (fmt : Format) (n m : Fin 32) (signalAll : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s) (phase : CycleExecReady s) (edges : FpOutcomeEdges P) (scope : P s.regs) :
    DecoderOutcome (Compare.program (real := real) select fmt n m signalAll).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t fp phaseT
  have same := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have scopeT : P t.regs := same ▸ scope
  cases select with
  | uncond compareZero =>
    exact compareCalculate_outcome (real := real) fmt n m compareZero signalAll none t cfgT phaseT edges scopeT
  | cond condition fallback =>
    let u := bumpState 669 t
    have bumped : bumpState 669 t = u := rfl
    have phaseU : CycleExecReady u := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := t) (t := u) rfl phaseT
    cases yes : Conditional.holds condition u.regs.PSTATE
    · have eq : (Prog.bump 669 (.test (fun s => Conditional.holds condition s.regs.PSTATE)
          (Compare.calculate (real := real) fmt n m false signalAll (some true))
          (Compare.finish (some false) fallback))).run t = (Compare.finish (some false) fallback).run u := by
        simp only [Prog.run_bump, Prog.run_test, bumped, yes, Bool.false_eq_true, ↓reduceIte]
      exact decoderOutcome_of_eq eq (compareFinish_outcome _ _ u phaseU)
    · have eq : (Prog.bump 669 (.test (fun s => Conditional.holds condition s.regs.PSTATE)
          (Compare.calculate (real := real) fmt n m false signalAll (some true))
          (Compare.finish (some false) fallback))).run t =
          (Compare.calculate (real := real) fmt n m false signalAll (some true)).run u := by
        simp only [Prog.run_bump, Prog.run_test, bumped, yes, ↓reduceIte]
      exact decoderOutcome_of_eq eq (compareCalculate_outcome (real := real) fmt n m false signalAll
        (some true) u cfgT phaseU edges scopeT)


end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
