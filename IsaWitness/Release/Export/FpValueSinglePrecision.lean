/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
public import IsaWitness.Release.Export.FpValueSingleRound
public import IsaWitness.Release.Export.FpValueSingleOperands
import IsaWitness.Release.Export.FpValueProduct
import IsaWitness.Release.Export.FpValueToInteger

/-! Precision conversion keeps the sign and high payload bits of a NaN and sets the quiet bit.
Finite nonzero numbers pass through the destination rounding rule.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath everyPath_bind everyPath_bump everyPath_refine everyPath_pure
  everyPath_signal0 fpcr0_DN bit01 join1_ofBool)

private theorem clear : Precision.clearFZ16 0#64 = 0#64 := rfl
private theorem mode : Precision.Mode.fpcr.model 0#64 = .FPRounding_TIEEVEN := rfl

private theorem wide_nan (a : BitVec 32) :
    Precision.quietNaN .single .double a =
      BitVec.ofBool (sign a) +++ 0xFFF#12 +++ (a.extractLsb' 0 22 +++ 0#29) := by
  rw [← join1_ofBool (sign a)]
  rfl

private theorem narrow_nan (a : BitVec 64) :
    Precision.quietNaN .double .single a =
      BitVec.ofBool (FpValue.sign a) +++ 0x1FF#9 +++ a.extractLsb' 29 22 := by
  rw [← join1_ofBool (FpValue.sign a)]
  have bits : (a.extractLsb' 0 51).extractLsb' 29 22 = a.extractLsb' 29 22 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [← bits]
  rfl

/-- Every path from float to double gives the specified bits, including for signed zeros and NaNs. -/
theorem floatToDouble_everyPath (a : BitVec 32) :
    EveryPath (Precision.convert (real := Rat) .single .double a 0#64) (· = floatToDouble a) := by
  unfold Precision.convert Precision.convertWithMode Precision.convertBody
  simp only [everyPath_bump, everyPath_bind]
  refine everyPath_refine _ _ _ ?_
  unfold Precision.unpackCV
  simp only [everyPath_bump, clear]
  refine unpackBase_everyPath a _ fun v h checked => ?_
  have nan : Precision.nan (classOf a) = isNaN a := by
    rw [Precision.nan, classOf_snan, classOf_qnan]
    unfold isSNaN
    cases isNaN a <;> cases a.getLsbD 22 <;> rfl
  have alt : Precision.altHalf .double 0#64 = false := rfl
  unfold Precision.afterUnpack floatToDouble
  by_cases hn : isNaN a = true
  · have hn' := nan.trans hn
    simp only [hn, hn', dite_true, ite_true, alt, Bool.false_eq_true, ite_false,
      fpcr0_DN, bit01, Precision.convertNaN, everyPath_bind, everyPath_bump,
      Bool.or_false, wide_nan]
    split <;> simp only [everyPath_bind, everyPath_signal0, everyPath_pure] <;> rfl
  have hn' : ¬ Precision.nan (classOf a) = true := by rw [nan]; exact hn
  simp only [ite_eq_right hn, dite_eq_right hn']
  by_cases hi : isInf a = true
  · have hi' := (classOf_inf a).trans hi
    simp only [hi, hi', dite_true, ite_true, alt, Bool.false_eq_true, ite_false, everyPath_pure]
    exact FpValue.inf_pack_signed _
  have hi' : ¬ (classOf a == .FPType_Infinity) = true := by rw [classOf_inf]; exact hi
  simp only [ite_eq_right hi, dite_eq_right hi']
  by_cases hz : isFloatZero a = true
  · have hz' := (classOf_zero a).trans hz
    simp only [hz, hz', dite_true, ite_true, everyPath_pure]
    exact FpValue.zero_pack _
  have hz' : ¬ (classOf a == .FPType_Zero) = true := by rw [classOf_zero]; exact hz
  simp only [ite_eq_right hz, dite_eq_right hz', clear, mode, everyPath_bind,
    processDenorms_everyPath, everyPath_pure, finite_value h hn (Bool.eq_false_iff.mpr hi)]
  exact FpValue.roundDouble_everyPath _ _

/-- Every path from double to float gives the specified bits, including for signed zeros and NaNs. -/
theorem doubleToFloat_everyPath (a : BitVec 64) :
    EveryPath (Precision.convert (real := Rat) .double .single a 0#64) (· = doubleToFloat a) := by
  unfold Precision.convert Precision.convertWithMode Precision.convertBody
  simp only [everyPath_bump, everyPath_bind]
  refine everyPath_refine _ _ _ ?_
  unfold Precision.unpackCV
  simp only [everyPath_bump, clear]
  refine FpValue.unpackBase_everyPath a _ fun v h checked => ?_
  have nan : Precision.nan (FpValue.classOf a) = FpValue.isNaN a := by
    rw [Precision.nan, FpValue.classOf_snan, FpValue.classOf_qnan]
    unfold FpValue.isSNaN
    cases FpValue.isNaN a <;> cases a.getLsbD 51 <;> rfl
  have alt : Precision.altHalf .single 0#64 = false := rfl
  unfold Precision.afterUnpack doubleToFloat
  by_cases hn : FpValue.isNaN a = true
  · have hn' := nan.trans hn
    simp only [hn, hn', dite_true, ite_true, alt, Bool.false_eq_true, ite_false,
      fpcr0_DN, bit01, Precision.convertNaN, everyPath_bind, everyPath_bump,
      Bool.or_false, narrow_nan]
    split <;> simp only [everyPath_bind, everyPath_signal0, everyPath_pure] <;> rfl
  have hn' : ¬ Precision.nan (FpValue.classOf a) = true := by rw [nan]; exact hn
  simp only [ite_eq_right hn, dite_eq_right hn']
  by_cases hi : FpValue.isInf a = true
  · have hi' := (FpValue.classOf_inf a).trans hi
    simp only [hi, hi', dite_true, ite_true, alt, Bool.false_eq_true, ite_false, everyPath_pure]
    exact inf_pack_signed _
  have hi' : ¬ (FpValue.classOf a == .FPType_Infinity) = true := by rw [FpValue.classOf_inf]; exact hi
  simp only [ite_eq_right hi, dite_eq_right hi']
  by_cases hz : FpValue.isDoubleZero a = true
  · have hz' := (FpValue.classOf_zero a).trans hz
    simp only [hz, hz', dite_true, ite_true, everyPath_pure]
    exact zero_pack _
  have hz' : ¬ (FpValue.classOf a == .FPType_Zero) = true := by rw [FpValue.classOf_zero]; exact hz
  simp only [ite_eq_right hz, dite_eq_right hz', clear, mode, everyPath_bind,
    FpValue.processDenorms_everyPath, everyPath_pure, FpValue.finite_value h hn (Bool.eq_false_iff.mpr hi)]
  exact roundFloat_everyPath _ _

end IsaWitness.Release.Export.FpValueSingle
end
