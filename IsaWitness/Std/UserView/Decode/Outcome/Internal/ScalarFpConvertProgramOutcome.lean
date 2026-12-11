/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarFpProgramOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpConvertRaises
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpToIntRaises
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpRoundedNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpMoveNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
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
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000


variable {P : Regs → Prop}

private theorem convertWriteback_outcome (fmt : Format) (dst : Fin 32) (merge : Bool) (seed : BitVec 128)
    (value : BitVec fmt.bits) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (Convert.writeback fmt dst merge seed value).run s := by
  cases merge
  · simp only [Convert.writeback, Bool.false_eq_true, ↓reduceIte]
    exact vectorWrite_outcome _ _ _ phase
  · simp only [Convert.writeback, ↓reduceIte, finish]
    exact vectorWrite_outcome _ _ _ phase

theorem convertProgram_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (dst : Fin 32) (src : BitVec 5) (unsigned : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (edges : FpOutcomeEdges P) (scope : P s.regs) :
    DecoderOutcome (Convert.program (real := real) fmt size dst src unsigned).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t fp phaseT
  have same := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp
  let plan := mergePlan (fpcrAt t.regs) t.regs
  let after := BtiStep.bumpsState plan.2 t
  let u := BtiStep.bumpsState [4196,4197] after
  have uRegs : u.regs = s.regs :=
    (BtiStep.bumpsState_regs _ _).trans ((BtiStep.bumpsState_regs _ _).trans same)
  have phaseU : CycleExecReady u := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := t) (t := u)
    ((BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)) phaseT
  have cfgU : ReadyBtiStep.ExecutionConfig u.regs := uRegs.symm ▸ cfg
  let ctrl := fpcrAt t.regs
  let seed := Convert.seedAt dst plan.1 u.regs
  let value := Convert.integerToFloatAt (real := real) fmt size unsigned
    (Convert.readInt size src u.regs) ctrl (Convert.zeroFraction size)
  have eq : (Prog.peek fpcrAt fun fpcr =>
      askMerging (fun _ => fpcr) (fun merge => Convert.transfer (real := real) fmt size dst src unsigned
        merge fpcr 4196 4197 (Convert.zeroFraction size))).run t =
        (value.lower (Convert.writeback fmt dst plan.1 seed)).run u := by
    simp only [Prog.run_peek, askMerging_run, Convert.transfer, BtiStep.run_bumps, value, ctrl, after, u, plan, seed]
  exact decoderOutcome_of_eq eq (Effects.lower_outcome value _ u cfgU phaseU edges (uRegs ▸ scope)
    (intToFloatAt_safe _ _ _ _ _ _) (fun v w _ readyW => convertWriteback_outcome fmt dst plan.1 seed v w readyW))

theorem toIntProgram_outcome {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (dst : BitVec 5) (src : Fin 32) (unsigned : Bool)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (edges : FpOutcomeEdges P) (scope : P s.regs) :
    DecoderOutcome (ToInt.program (real := real) fmt size dst src unsigned).run s := by
  apply fpCheckProgram_outcome _ s cfg access
  intro t fp phaseT
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
    (checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp).symm ▸ cfg
  let after := BtiStep.bumpsState (mergePlan (fpcrAt t.regs) t.regs).2 t
  let u := BtiStep.bumpsState [4196,4197] after
  have uRegs : u.regs = t.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)
  have phaseU : CycleExecReady u := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := t) (t := u)
    ((BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)) phaseT
  have cfgU : ReadyBtiStep.ExecutionConfig u.regs := uRegs.symm ▸ cfgT
  let ctrl := fpcrAt t.regs
  let value := ToInt.convertAt (real := real) fmt size unsigned (SimdReg.readV src fmt.bits u.regs)
    ctrl .towardZero 0
  have eq : (Prog.peek fpcrAt fun fpcr =>
      askMerging (fun _ => fpcr) (fun _ => ToInt.transfer (real := real) fmt size dst src unsigned
        fpcr .towardZero 4196 4197 0)).run t = (value.lower (ToInt.writeback size dst)).run u := by
    simp only [Prog.run_peek, askMerging_run, ToInt.transfer, BtiStep.run_bumps, value, ctrl, after, u]
  have raises : SafeRaises value := by
    unfold value ToInt.convertAt
    cases size <;> exact floatToInteger_safe _ _ _ _ _ _ _
  have scopeU : P u.regs := (uRegs.trans
    (checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 fp)) ▸ scope
  exact decoderOutcome_of_eq eq (Effects.lower_outcome value _ u cfgU phaseU edges scopeU raises fun v w _ readyW => by
    let bits := Sail.BitVec.zeroExtend v 64
    have actual : (ToInt.writeback size dst v).run w = .ok () {w with regs := AddSubShift.writeX64 dst bits w.regs} :=
      GprResult.run [] dst (fun _ => bits) w
    exact cycleDecodeOutcome_of_ok actual (cycleExecReady_writeX64 w readyW dst bits))


end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
