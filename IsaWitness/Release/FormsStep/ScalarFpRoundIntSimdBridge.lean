/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge

/-! # `Release.FormsStep.ScalarFpRoundIntSimdBridge`:
    SIMD `Prog` bridges for 18 SIMD RoundInt forms (D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpRoundIntSimdBridge
open Sail Sail.SailReal ArmFull IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge

private theorem simdRI_program_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    {fmt : Forms.ScalarFP.Format} {w : Nat}
    (g : Forms.ScalarFP.SimdRoundIntegral.Layout fmt w)
    (precise : Bool) (mode : Forms.ScalarFP.ToFixed.Rounding) (d n : Fin 32) :
    Forms.ScalarFP.SimdRoundIntegral.program (real := real) g precise mode d n =
      SimdFpRoundIntHalf.sProgram (real := real) (toSimdRILayout g) precise
        (toFpRounding mode) d n := by
  unfold Forms.ScalarFP.SimdRoundIntegral.program SimdFpRoundIntHalf.sProgram
    Forms.ScalarFP.SimdRoundIntegral.loopProgram SimdFpRoundIntHalf.sLoopProgram
  have hlane (op : BitVec w) :
      Forms.ScalarFP.SimdRoundIntegral.laneProgram (real := real) (fmt := fmt)
        (w := w) precise mode op =
      SimdFpRoundIntHalf.sLaneProgram (real := real) (fmt := toFormat fmt) (w := w) precise
        (toFpRounding mode) op := by
    funext i a k
    unfold Forms.ScalarFP.SimdRoundIntegral.laneProgram SimdFpRoundIntHalf.sLaneProgram
    apply congrArg (Prog.peek _)
    funext fpcr
    cases g <;> exact ri_compute_eq _ mode precise _ fpcr _
  cases g with
  | halves wide =>
    cases wide <;> (
      apply congrArg Forms.Impl.SimdAccess.checkAdvSimd
      apply congrArg (Prog.peek _)
      funext op
      apply congrArg (Prog.choose _ _)
      funext seed
      apply congrArg (Prog.bump _)
      exact congrArg (fun f => Forms.Impl.RangeTransfer.program _ f seed _) (hlane op))
  | singles wide =>
    cases wide <;> (
      apply congrArg Forms.Impl.SimdAccess.checkAdvSimd
      apply congrArg (Prog.peek _)
      funext op
      apply congrArg (Prog.choose _ _)
      funext seed
      apply congrArg (Prog.bump _)
      exact congrArg (fun f => Forms.Impl.RangeTransfer.program _ f seed _) (hlane op))
  | doubles =>
    apply congrArg Forms.Impl.SimdAccess.checkAdvSimd
    apply congrArg (Prog.peek _)
    funext op
    apply congrArg (Prog.choose _ _)
    funext seed
    apply congrArg (Prog.bump _)
    exact congrArg (fun f => Forms.Impl.RangeTransfer.program _ f seed _) (hlane op)

private theorem simdRI_accept_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fixed : Forms.ScalarFP.ToFixed.Rounding)
    (precise : Bool) {fmt : Forms.ScalarFP.Format} {w : Nat}
    (g : Forms.ScalarFP.SimdRoundIntegral.Layout fmt w) (d n : Fin 32) :
    Forms.ScalarFP.SimdRoundIntegral.accept real site bti current fixed precise g d n =
      SimdFpRoundIntHalf.sAccept real site bti current (toFpRounding fixed) precise
        (toSimdRILayout g) d n := by
  unfold Forms.ScalarFP.SimdRoundIntegral.accept SimdFpRoundIntHalf.sAccept
  apply congrArg (Prog.bump site)
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte, Forms.Impl.EodCases.eodW,
    Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, simdRI_program_eq]
  · simp only [↓reduceIte]
    apply congrArg (Prog.peek _)
    funext fpcr
    simp only [Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, ← fpcrMode_eq, simdRI_program_eq]

public theorem simdRI_vectorProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (site : Nat) (bti current half : Bool) (fixed : Forms.ScalarFP.ToFixed.Rounding)
    (precise : Bool) (sz q : BitVec 1) (d n : Fin 32) :
    Forms.ScalarFP.SimdRoundIntegral.vectorProg real site bti current half fixed precise sz q d n =
      SimdFpRoundIntHalf.sVectorProg real site bti current half (toFpRounding fixed) precise
        sz q d n := by
  unfold Forms.ScalarFP.SimdRoundIntegral.vectorProg SimdFpRoundIntHalf.sVectorProg
    Forms.ScalarFP.SimdRoundIntegral.reject FpKit.eodInvalid
  rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
    cases half <;>
    simp only [Forms.Impl.SimdAccess.testRegs, Std.SimdAccess.testRegs,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, simdRI_accept_eq, toSimdRILayout] <;> rfl

private theorem simdRIN_program_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    {width : Forms.ScalarFP.RoundIntegralN.Width} {w : Nat}
    (g : Forms.ScalarFP.SimdRoundIntegralN.Layout width w)
    (size : Forms.ScalarFP.RoundIntegralN.Width) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (d n : Fin 32) :
    Forms.ScalarFP.SimdRoundIntegralN.program (real := real) g size mode d n =
      SimdFpRoundIntN.program (real := real) (toSimdRINLayout g) (toRIWidth size)
        (toFpRounding mode) d n := by
  unfold Forms.ScalarFP.SimdRoundIntegralN.program SimdFpRoundIntN.program
    Forms.ScalarFP.SimdRoundIntegralN.loopProgram SimdFpRoundIntN.loopProgram
  have hlane (op : BitVec w) :
      Forms.ScalarFP.SimdRoundIntegralN.laneProgram (real := real) (width := width)
        (w := w) size mode op =
      SimdFpRoundIntN.laneProgram (real := real) (width := toRIWidth width) (w := w)
        (toRIWidth size)
        (toFpRounding mode) op := by
    funext i a k
    unfold Forms.ScalarFP.SimdRoundIntegralN.laneProgram SimdFpRoundIntN.laneProgram
    apply congrArg (Prog.peek _)
    funext fpcr
    cases g <;> exact rin_compute_eq _ size mode _ fpcr _
  cases g with
  | singles wide =>
    cases wide <;> (
      apply congrArg Forms.Impl.SimdAccess.checkAdvSimd
      apply congrArg (Prog.peek _)
      funext op
      apply congrArg (Prog.choose _ _)
      funext seed
      apply congrArg (Prog.bump _)
      exact congrArg (fun f => Forms.Impl.RangeTransfer.program _ f seed _) (hlane op))
  | doubles =>
    apply congrArg Forms.Impl.SimdAccess.checkAdvSimd
    apply congrArg (Prog.peek _)
    funext op
    apply congrArg (Prog.choose _ _)
    funext seed
    apply congrArg (Prog.bump _)
    exact congrArg (fun f => Forms.Impl.RangeTransfer.program _ f seed _) (hlane op)

private theorem simdRIN_accept_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti current : Bool) (size : Forms.ScalarFP.RoundIntegralN.Width)
    {width : Forms.ScalarFP.RoundIntegralN.Width} {w : Nat}
    (g : Forms.ScalarFP.SimdRoundIntegralN.Layout width w) (d n : Fin 32) :
    Forms.ScalarFP.SimdRoundIntegralN.accept real bti current size g d n =
      SimdFpRoundIntN.accept real bti current (toRIWidth size) (toSimdRINLayout g) d n := by
  unfold Forms.ScalarFP.SimdRoundIntegralN.accept SimdFpRoundIntN.accept
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte, Forms.Impl.EodCases.eodW,
    Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, simdRIN_program_eq, toFpRounding]
  · simp only [↓reduceIte]
    apply congrArg (Prog.peek _)
    funext fpcr
    simp only [Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, ← fpcrMode_eq, simdRIN_program_eq]

public theorem simdRIN_vectorProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti current : Bool) (size : Forms.ScalarFP.RoundIntegralN.Width)
    (sz q : BitVec 1) (d n : Fin 32) :
    Forms.ScalarFP.SimdRoundIntegralN.vectorProg real bti current size sz q d n =
      SimdFpRoundIntN.vectorProg real bti current (toRIWidth size) sz q d n := by
  unfold Forms.ScalarFP.SimdRoundIntegralN.vectorProg SimdFpRoundIntN.vectorProg
    Forms.ScalarFP.SimdRoundIntegralN.reject FpKit.eodInvalid
  rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
    simp only [Forms.Impl.SimdAccess.testRegs, Std.SimdAccess.testRegs,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, simdRIN_accept_eq, toSimdRINLayout] <;> rfl

end IsaWitness.Release.FormsStep.ScalarFpRoundIntSimdBridge
