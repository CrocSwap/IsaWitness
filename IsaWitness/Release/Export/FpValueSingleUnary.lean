/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleRound
import IsaWitness.ModelIface.Core.Export.SailLib

/-! Sign changes act directly on the bits. Integer conversion rounds once.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (EveryPath everyPath_alt everyPath_bind fpcr0_clear)

/-- The input is a signed or unsigned 32-bit or 64-bit integer with no fractional bits. -/
theorem floatOfInteger_everyPath (size : Convert.IntSize) (unsigned : Bool) (x : BitVec size.bits) :
    EveryPath (Convert.integerToFloatAt (real := Rat) .single size unsigned x 0#64
      (Convert.zeroFraction size)) (· = floatOfInt (if unsigned then (x.toNat : Int) else x.toInt)) := by
  unfold Convert.integerToFloatAt
  simp only [fpcr0_clear, show rounding 0#64 = .FPRounding_TIEEVEN from rfl]
  rw [EveryPath]
  split
  · rename_i h
    have e : ((if unsigned then (x.toNat : Int) else x.toInt : Int) : Rat) = 0 := of_decide_eq_true h
    rw [EveryPath]
    unfold floatOfInt
    rw [e]
    exact (show floatOfInt 0 = 0 by decide +kernel).symm
  · exact roundFloat_everyPath _ _

private theorem signBits (neg : Bool) (a : BitVec 32) :
    EveryPath (Sign.value Rat neg .single a 0#64) (· = Sign.bits neg .single a) := by
  unfold Sign.value
  simp only [EveryPath, everyPath_bind, everyPath_alt]
  intro alt
  cases alt <;> rfl

/-- Negation flips only bit 31 on every path, including for NaNs. -/
theorem floatNeg_everyPath (a : BitVec 32) :
    EveryPath (Sign.value Rat true .single a 0#64) (· = floatNeg a) := by
  refine (signBits true a).mono fun _ h => h.trans ?_
  change (~~~BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 31])) +++ (a.extractLsb' 0 31) = floatNeg a
  have top : BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 31]) =
      BitVec.ofBool (sign a) := FpValue.join1_ofBool _
  rw [top]
  have mask : ∀ i, i < 32 → signBit.getLsbD i = decide (i = 31) := by decide
  have maskAt : ∀ i (h : i < 32), signBit[i] = decide (i = 31) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases l : i < 31
  · simp [floatNeg, mask i hi, l, show i ≠ 31 by omega]
  · have : i = 31 := by omega
    subst i
    simp [floatNeg, sign, maskAt 31 (by decide)]

/-- Absolute value clears only bit 31 on every path, including for NaNs. -/
theorem floatAbs_everyPath (a : BitVec 32) :
    EveryPath (Sign.value Rat false .single a 0#64) (· = floatAbs a) := by
  refine (signBits false a).mono fun _ h => h.trans ?_
  change (0#1) +++ (a.extractLsb' 0 31) = floatAbs a
  have mask : ∀ i, i < 32 → signBit.getLsbD i = decide (i = 31) := by decide
  have maskAt : ∀ i (h : i < 32), signBit[i] = decide (i = 31) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases l : i < 31
  · simp [floatAbs, maskAt i hi, l, hi, show i ≠ 31 by omega]
  · have : i = 31 := by omega
    subst i
    simp [floatAbs, mask 31 (by decide)]

end IsaWitness.Release.Export.FpValueSingle
end
