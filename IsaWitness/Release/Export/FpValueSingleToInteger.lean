/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
public import IsaWitness.Release.Export.FpValueSingleOperands
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.FpValueToInteger

/-! Both integer widths use truncation toward zero and saturation.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath bit01 clamp_inf clamp_zero everyPath_alt everyPath_bind
  everyPath_bumps fpcr0_AH unpacked_int)

private theorem to_fixed32 (s : Format) (u : Bool) (a : BitVec 32) :
    EveryPath (ToFixed.floatToIntegerScaled (real := Rat) .single s 0 .towardZero u a 0#64)
      (fun r => r = integerOfFloat s.bits u a) := by
  unfold ToFixed.floatToIntegerScaled
  simp only [everyPath_bumps, everyPath_bind, everyPath_alt, fpcr0_AH, bit01, Bool.and_false, Bool.not_false]
  intro _
  refine unpackWithExceptions_everyPath a _ fun v hv => ?_
  refine (unpacked_int s u _ _ v).mono fun r hr => ?_
  rw [hr, integerOfFloat]
  by_cases na : isNaN a = true
  · rw [ite_eq_left na]
    rw [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at na
    rw [hv.nan na.1 na.2, clamp_zero]
    cases s <;> rfl
  rw [ite_eq_right na]
  cases ia : isInf a with
  | true =>
    rw [ite_eq_left rfl]
    rw [isInf, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ia
    rw [hv.inf ia.1 ia.2, clamp_inf]
  | false =>
    rw [ite_eq_right Bool.false_ne_true, finite_value hv na ia]

/-- On every path the conversion truncates toward zero and saturates to the selected range. -/
theorem integerOfFloat_everyPath (size : Convert.IntSize) (unsigned : Bool) (a : BitVec 32) :
    EveryPath (ToInt.convertAt (real := Rat) .single size unsigned a 0#64 .towardZero 0)
      (fun r => r = integerOfFloat size.bits unsigned a) := by
  cases size
  · exact to_fixed32 .single unsigned a
  · exact to_fixed32 .double unsigned a

end IsaWitness.Release.Export.FpValueSingle
end
