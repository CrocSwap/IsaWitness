/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueRoundingWords
public import IsaWitness.Release.Export.FpValueExact
public import IsaWitness.Release.Export.FpValueToInteger

/-! Large finite doubles are already whole and all finite results are exact.
These statements concern the result with FPCR zero. FPSR may change and is outside the claims. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl.Forms.ScalarFP

private theorem whole_int (m : ToFixed.Rounding) (z : Int) : wholeOf m z = z := by
  have sub : (z : Rat) - z = 0 := by grind
  have lt : ¬ (0 : Rat) > 1/2 := by decide +kernel
  have ne : ((0 : Rat) == 1/2) = false := by decide +kernel
  cases m <;> simp [wholeOf, Rat.floor_intCast, sub, lt, ne]

private theorem magnitude (a : BitVec 64) :
    absolute (toRat a) = size .double (expo a * BinaryFormat.double.base + frac a) := by
  have ht : frac a < BinaryFormat.double.base := (a.extractLsb' 0 52).isLt
  have hu : units .double (expo a * BinaryFormat.double.base + frac a) = mag a :=
    units_fields _ _ _ ht
  have hn := size_nonneg .double (expo a * BinaryFormat.double.base + frac a)
  rw [size, hu] at hn ⊢
  unfold absolute toRat val
  cases sign a <;> simp only [ite_true, Bool.false_eq_true, ite_false, Rat.intCast_neg,
    Rat.intCast_natCast, Rat.neg_mul] <;> grind

private theorem small_expo (a : BitVec 64) (h : expo a < 1075) :
    absolute (toRat a) < (2 : Rat)^52 := by
  rw [magnitude]
  have hf : frac a < 2^52 := (a.extractLsb' 0 52).isLt
  have eq : size .double (1075 * BinaryFormat.double.base) = (2 : Rat)^52 := by decide +kernel
  rw [← eq]
  apply size_lt
  change expo a * 2^52 + frac a < 1075 * 2^52
  omega

private theorem large_int (a : BitVec 64) (h : (2 : Rat)^52 ≤ absolute (toRat a)) :
    ∃ z : Int, toRat a = z := by
  have he : 1075 ≤ expo a := Nat.le_of_not_lt fun e => Rat.not_le.mpr (small_expo a e) h
  let t := (2^52 + frac a) * 2^(expo a - 1075)
  have ht : mag a = t * 2^1074 := by
    rw [mag, ite_eq_right (by omega)]
    unfold t
    have e : expo a - 1 = expo a - 1075 + 1074 := by omega
    rw [e, Nat.pow_add, Nat.mul_assoc]
  let z : Int := if sign a then -(t : Int) else t
  have shifted (k : Nat) (hk : mag a = t * 2^k) : val a = z * 2^k := by
    unfold val z
    rw [hk, Int.natCast_mul, Int.natCast_pow]
    split <;> simp [Int.neg_mul]
  have hv := shifted 1074 ht
  refine ⟨z, ?_⟩
  rw [toRat, hv, Rat.intCast_mul, Rat.intCast_pow, Rat.mul_assoc]
  change (z : Rat) * ((2 : Rat)^1074 * ((2 : Rat)^1074)⁻¹) = _
  rw [Rat.mul_inv_cancel _ (two_pow_ne _), Rat.mul_one]

private theorem zero_value (a : BitVec 64) (z : mag a = 0) : toRat a = 0 := by
  simp [toRat, val, z]

private theorem finite_formula (m : ToFixed.Rounding) (a : BitVec 64)
    (f : expo a ≠ 2047) (nz : mag a ≠ 0) :
    doubleToWhole m a =
      if wholeOf m (toRat a) = 0 then pack64 (sign a) 0 else doubleOfInt (wholeOf m (toRat a)) := by
  simp [doubleToWhole, isNaN, isInf, isDoubleZero, f, nz]

/-- Every finite double of magnitude at least 2^52 keeps all its bits in all five modes. -/
theorem doubleToWhole_large (m : ToFixed.Rounding) (a : BitVec 64)
    (finite : expo a ≠ 2047) (large : (2 : Rat)^52 ≤ absolute (toRat a)) :
    doubleToWhole m a = a := by
  have ne : toRat a ≠ 0 := by
    intro z
    rw [z] at large
    exact (by decide : ¬ (2 : Rat)^52 ≤ absolute 0) large
  have nz : mag a ≠ 0 := fun z => ne (zero_value a z)
  obtain ⟨z, hz⟩ := large_int a large
  have zn : z ≠ 0 := by intro e; rw [e, Rat.intCast_zero] at hz; exact ne hz
  rw [finite_formula m a finite nz, hz, whole_int, ite_eq_right zn, doubleOfInt,
    ← hz, nearestDouble_exact a finite nz]

private theorem small_bound (m : ToFixed.Rounding) (x : Rat) (h : absolute x < (2 : Rat)^52) :
    (wholeOf m x).natAbs ≤ 2^53 := by
  have l : -(2^52 : Int) ≤ x.floor := by
    rw [Rat.le_floor_iff, Rat.intCast_neg, Rat.intCast_pow]
    change -(2^52 : Rat) ≤ x
    unfold absolute at h
    split at h <;> grind
  have u : x.floor < (2^52 : Int) := by
    rw [Rat.floor_lt_iff, Rat.intCast_pow]
    change x < (2^52 : Rat)
    unfold absolute at h
    split at h <;> grind
  unfold wholeOf
  dsimp only
  split <;> omega

private theorem small_finite (z : Int) (h : z.natAbs ≤ 2^53) :
    expo (doubleOfInt z) ≠ 2047 := by
  have lo : absolute (toRat (doubleOfInt z)) ≤ (2 : Rat)^53 := by
    rw [toRat_doubleOfInt z h, ← show ((2^53 : Int) : Rat) = (2 : Rat)^53 from Rat.intCast_pow 2 53]
    unfold absolute
    split
    · rw [← Rat.intCast_neg, Rat.intCast_le_intCast]; omega
    · rw [Rat.intCast_le_intCast]; omega
  intro e
  rw [magnitude, e] at lo
  have hi : (2 : Rat)^53 < size .double (2047 * BinaryFormat.double.base) := by decide +kernel
  exact Rat.not_le.mpr hi (Rat.le_trans (size_le .double (Nat.le_add_right _ _)) lo)

private theorem exact_result (m : ToFixed.Rounding) (a : BitVec 64) (f : expo a ≠ 2047) :
    expo (doubleToWhole m a) ≠ 2047 ∧ toRat (doubleToWhole m a) = (wholeOf m (toRat a) : Rat) := by
  by_cases big : (2 : Rat)^52 ≤ absolute (toRat a)
  · obtain ⟨z,hz⟩ := large_int a big
    rw [doubleToWhole_large m a f big, hz, whole_int]
    exact ⟨f,rfl⟩
  by_cases zero : mag a = 0
  · have same : doubleToWhole m a = a := by
      simp [doubleToWhole, isNaN, isInf, isDoubleZero, f, zero]
    rw [same, zero_value a zero, ← Rat.intCast_zero, whole_int]
    exact ⟨f,rfl⟩
  have bound := small_bound m (toRat a) (Rat.not_le.mp big)
  rw [finite_formula m a f zero]
  split
  · rename_i e
    rw [e]
    cases sign a <;> decide +kernel
  · exact ⟨small_finite _ bound, toRat_doubleOfInt _ bound⟩

/-- Rounding a finite double to a whole number always gives a finite double. -/
theorem doubleToWhole_finite (m : ToFixed.Rounding) (a : BitVec 64) (finite : expo a ≠ 2047) :
    expo (doubleToWhole m a) ≠ 2047 :=
  (exact_result m a finite).1

/-- The result represents the chosen integer exactly, including when it is zero. -/
theorem toRat_doubleToWhole (m : ToFixed.Rounding) (a : BitVec 64) (finite : expo a ≠ 2047) :
    toRat (doubleToWhole m a) = (wholeOf m (toRat a) : Rat) :=
  (exact_result m a finite).2

private theorem quiet_nan (a : BitVec 64) (na : isNaN a = true) : isNaN (quiet a) = true := by
  rw [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at na ⊢
  constructor
  · unfold expo quiet
    rw [BitVec.extractLsb'_or, show (0x0008000000000000#64).extractLsb' 52 11 = 0#11 from rfl,
      BitVec.or_zero]
    exact na.1
  · intro h
    have hz : (quiet a).extractLsb' 0 52 = 0 := BitVec.eq_of_toNat_eq h
    have bit := congrArg (fun b : BitVec 52 => b.getLsbD 51) hz
    simp [quiet] at bit

/-- Rounding toward zero before integer conversion preserves the result for every input and width. -/
theorem integerOfDouble_towardZero (w : Nat) (unsigned : Bool) (a : BitVec 64) :
    integerOfDouble w unsigned (doubleToWhole .towardZero a) = integerOfDouble w unsigned a := by
  by_cases na : isNaN a = true
  · rw [doubleToWhole, ite_eq_left na, integerOfDouble, ite_eq_left (quiet_nan a na),
      integerOfDouble, ite_eq_left na]
  cases hi : isInf a with
  | true => rw [doubleToWhole, ite_eq_right na, ite_eq_left hi]
  | false =>
    have f := finite_expo a na hi
    have g := doubleToWhole_finite .towardZero a f
    have eq : wholeOf .towardZero (toRat a) = truncateRat (toRat a) := by
      simp [wholeOf, truncateRat]
    simp only [integerOfDouble, toRat_doubleToWhole _ _ f, eq, truncateRat_int]
    simp [isNaN, isInf, f, g]

end IsaWitness.Release.Export.FpValue
end
