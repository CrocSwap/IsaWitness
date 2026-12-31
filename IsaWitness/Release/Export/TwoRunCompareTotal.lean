/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCompare

/-! These five result functions return zero on failed geometry decoding.
The program equations still require valid arrangements. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunCompare
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open VectorArithmetic
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- CmgeReg gives the bank value even when geometry decoding returns none. -/
theorem cmgeRegV_value_all (s : State) (x : CmgeReg.Fields) :
    (CmgeReg.result x s.regs).zeroExtend 128 = cmgeRegV (bank s) x := by
  cases h : CmgeReg.geometry x with
  | none => simp [CmgeReg.result, cmgeRegV, h]
  | some g => exact cmgeRegV_value s x h

/-- CmgtReg gives the bank value even when geometry decoding returns none. -/
theorem cmgtRegV_value_all (s : State) (x : CmgtReg.Fields) :
    (CmgtReg.result x s.regs).zeroExtend 128 = cmgtRegV (bank s) x := by
  cases h : CmgtReg.geometry x with
  | none => simp [CmgtReg.result, cmgtRegV, h]
  | some g => exact cmgtRegV_value s x h

/-- CmgtZero gives the bank value even when geometry decoding returns none. -/
theorem cmgtZeroV_value_all (s : State) (x : CmgtZero.Fields) :
    (CmgtZero.result x s.regs).zeroExtend 128 = cmgtZeroV (bank s) x := by
  cases h : CmgtZero.geometry x with
  | none => simp [CmgtZero.result, cmgtZeroV, h]
  | some g => exact cmgtZeroV_value s x h

/-- CmleZero gives the bank value even when geometry decoding returns none. -/
theorem cmleZeroV_value_all (s : State) (x : CmleZero.Fields) :
    (CmleZero.result x s.regs).zeroExtend 128 = cmleZeroV (bank s) x := by
  cases h : CmleZero.geometry x with
  | none => simp [CmleZero.result, cmleZeroV, h]
  | some g => exact cmleZeroV_value s x h

/-- Cmtst gives the bank value even when geometry decoding returns none. -/
theorem cmtstV_value_all (s : State) (x : Cmtst.Fields) :
    (Cmtst.result x s.regs).zeroExtend 128 = cmtstV (bank s) x := by
  cases h : Cmtst.geometry x with
  | none => simp [Cmtst.result, cmtstV, h]
  | some g => exact cmtstV_value s x h

end IsaWitness.Release.Export.TwoRunCompare
end
