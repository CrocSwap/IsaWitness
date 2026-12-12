/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyLanes
public import IsaWitness.Std.Cycle.Proof.FpOnlyPrecision
public import IsaWitness.Std.Forms.ScalarFP.SimdNarrowFPValue
public import IsaWitness.Std.Forms.ScalarFP.SimdOddNarrowValue
import all IsaWitness.Std.Forms.ScalarFP.SimdOddNarrowValue.Defs

/-! # FpOnlyWidth: SIMD FP widening and narrowing keep the relaxed FP form exit

`FCVTL{2}`, `FCVTN{2}` and `FCVTXN{2}` (scalar and vector): the body after the access guards is `FpStop`, so the
form exit is `FormExitFP` given the census call-argument scope. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem FpStop.widenLane (src dst : Format) {w out : Nat} (op : BitVec w) (i : Nat) (prior : BitVec out)
    {next : BitVec out → Prog} (h : ∀ v, FpStop (next v)) :
    FpStop (SimdWidenFP.laneProgram (real := real) src dst op i prior next) := by
  unfold SimdWidenFP.laneProgram
  exact FpStop.fpLane _ _ (fun c => FpOnly.convertPrecision (real := real) src dst _ c) fun _ => h _

theorem widen_body (g : SimdWidenFP.Layout) (high : Bool) (d n : Fin 32) :
    FpStop (.peek (Forms.VectorArithmetic.Parts.read high n) (fun op =>
      .choose 4241 (.bits 128) (SimdWidenFP.loopProgram (real := real) g op d))) :=
  FpStop.peek fun _ => FpStop.choose (d := Undef.bits 128) trivial fun _ =>
    FpStop.rangeTransfer _ _ _ _ (fun _ _ _ hk => FpStop.widenLane _ _ _ _ _ hk) fun _ => FpStop.writeV _ _

theorem widen_formExitFP {W : Footprint} {x r : State} (g : SimdWidenFP.Layout) (high : Bool) (d n : Fin 32)
    (hi : ExecInvP W x r)
    (args : (SimdWidenFP.program (real := real) g high d n).CallArgs @ErrorCallQ (fun _ => True)) :
    FormExitFP (SimdWidenFP.program (real := real) g high d n) x r := by
  unfold SimdWidenFP.program at args ⊢
  exact formExitFP_checkAdvSimd_fpStop hi (widen_body g high d n) args

theorem narrow_body (g : SimdNarrowFP.Layout) (high : Bool) (d n : Fin 32) :
    FpStop (.peek (SimdReg.readV n 128) (fun op =>
      .choose 4243 (.bits 64) (SimdNarrowFP.loopProgram (real := real) g op high d))) :=
  FpStop.peek fun _ => FpStop.choose (d := Undef.bits 64) trivial fun _ =>
    FpStop.rangeTransfer _ _ _ _ (fun _ _ _ hk => FpStop.widenLane _ _ _ _ _ hk) fun _ => FpStop.writeV _ _

theorem narrow_formExitFP {W : Footprint} {x r : State} (g : SimdNarrowFP.Layout) (high : Bool) (d n : Fin 32)
    (hi : ExecInvP W x r)
    (args : (SimdNarrowFP.program (real := real) g high d n).CallArgs @ErrorCallQ (fun _ => True)) :
    FormExitFP (SimdNarrowFP.program (real := real) g high d n) x r := by
  unfold SimdNarrowFP.program at args ⊢
  exact formExitFP_checkAdvSimd_fpStop hi (narrow_body g high d n) args

theorem oddWrite (g : SimdOddNarrow.Shape) (d : Fin 32) (merge : Bool) (out : BitVec 128) :
    FpStop (SimdOddNarrow.write g d merge out) := by
  unfold SimdOddNarrow.write
  split
  · exact FpStop.writeV _ _
  · cases g <;> exact FpStop.writeV _ _

theorem oddLoop (g : SimdOddNarrow.Shape) (d : Fin 32) (operand : BitVec (2 * g.width)) (fpcr : BitVec 64)
    (merge : Bool) (seed : BitVec 128) :
    FpStop (SimdOddNarrow.loopProgram (real := real) g d operand fpcr merge seed) := by
  unfold SimdOddNarrow.loopProgram
  refine FpStop.rangeTransfer _ _ _ _ (fun _ _ _ hk => ?_) (oddWrite g d merge)
  unfold SimdOddNarrow.stepProg
  exact FpOnly.lower (FpOnly.convertWithMode (real := real) _ _ _ _ _) fun _ => hk _

theorem odd_body (g : SimdOddNarrow.Shape) (d n : Fin 32) :
    FpStop (.peek (SimdReg.readV n (2 * g.width)) (fun operand =>
      .peek fpcrAt (SimdOddNarrow.mergeProg (real := real) g d operand))) := by
  refine FpStop.peek fun operand => FpStop.peek fun fpcr => ?_
  have res : ∀ merge, FpStop (SimdOddNarrow.resultProg (real := real) g d operand fpcr merge) := by
    intro merge
    unfold SimdOddNarrow.resultProg
    split
    · exact FpStop.peek fun _ => oddLoop g d operand fpcr true _
    · exact oddLoop g d operand fpcr false _
  show FpStop (SimdOddNarrow.mergeProg (real := real) g d operand fpcr)
  unfold SimdOddNarrow.mergeProg
  split
  · exact FpStop.merging (fun _ => fpcr) (k := SimdOddNarrow.resultProg (real := real) g d operand fpcr) res
  · exact res false

theorem odd_formExitFP {W : Footprint} {x r : State} (g : SimdOddNarrow.Shape) (d n : Fin 32)
    (hi : ExecInvP W x r)
    (args : (SimdOddNarrow.program (real := real) g d n).CallArgs @ErrorCallQ (fun _ => True)) :
    FormExitFP (SimdOddNarrow.program (real := real) g d n) x r := by
  unfold SimdOddNarrow.program at args ⊢
  exact formExitFP_checkAdvSimd_fpStop hi (odd_body g d n) args

end
end IsaWitness.Std.Cycle.Proof
