/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueArithmetic
public import IsaWitness.Release.Export.FpValueRound

/-! Negation and absolute value act directly on the sign bit. Conversion from an integer
rounds once, with ties to even. FPCR is zero. FPSR may change and these results say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

/-- The input is a signed or unsigned 32-bit or 64-bit integer with no fractional bits. -/
theorem doubleOfInteger_everyPath (size : Convert.IntSize) (unsigned : Bool) (x : BitVec size.bits) :
    EveryPath (Convert.integerToFloatAt (real := Rat) .double size unsigned x 0#64
      (Convert.zeroFraction size)) (· = doubleOfInt (if unsigned then (x.toNat : Int) else x.toInt)) := by
  unfold Convert.integerToFloatAt
  simp only [fpcr0_clear, show rounding 0#64 = .FPRounding_TIEEVEN from rfl]
  rw [EveryPath]
  split
  · rename_i h
    have e : ((if unsigned then (x.toNat : Int) else x.toInt : Int) : Rat) = 0 := of_decide_eq_true h
    rw [EveryPath]
    unfold doubleOfInt
    rw [e]
    exact (show doubleOfInt 0 = 0 from doubleOfInt_examples.1).symm
  · exact roundDouble_everyPath _ _

private theorem signBits (neg : Bool) (a : BitVec 64) :
    EveryPath (Sign.value Rat neg .double a 0#64) (· = Sign.bits neg .double a) := by
  unfold Sign.value
  simp only [EveryPath, everyPath_bind, everyPath_alt]
  intro alt
  cases alt <;> rfl

/-- Negation flips only bit 63 on every path, including for NaNs. -/
theorem doubleNeg_everyPath (a : BitVec 64) :
    EveryPath (Sign.value Rat true .double a 0#64) (· = doubleNeg a) := by
  refine (signBits true a).mono fun _ h => h.trans ?_
  change (~~~BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 63])) +++ (a.extractLsb' 0 63) = doubleNeg a
  rw [sign_field]
  have mask : ∀ i, i < 64 → (0x8000000000000000#64).getLsbD i = decide (i = 63) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases l : i < 63
  · simp [doubleNeg, mask i hi, l, show i ≠ 63 by omega]
  · have : i = 63 := by omega
    subst i
    simp [doubleNeg, sign]

/-- Absolute value clears only bit 63 on every path, including for NaNs. -/
theorem doubleAbs_everyPath (a : BitVec 64) :
    EveryPath (Sign.value Rat false .double a 0#64) (· = doubleAbs a) := by
  refine (signBits false a).mono fun _ h => h.trans ?_
  change (0#1) +++ (a.extractLsb' 0 63) = doubleAbs a
  have mask : ∀ i, i < 64 → (0x7FFFFFFFFFFFFFFF#64).getLsbD i = decide (i < 63) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases l : i < 63
  · simp [doubleAbs, mask i hi, l]
  · have : i = 63 := by omega
    subst i
    simp [doubleAbs]

end IsaWitness.Release.Export.FpValue
end
