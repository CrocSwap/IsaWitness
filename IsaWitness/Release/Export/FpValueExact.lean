/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueArithmetic
public import IsaWitness.Release.Export.FpValueRound

/-! These lemmas tell when rounding, truncating and converting integers preserve the exact value.
FPCR is zero. FPSR may change and these results say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue

private theorem toNat_fields (a : BitVec 64) :
    a.toNat = (sign a).toNat * 2 ^ 63 + expo a * 2 ^ 52 + frac a := by
  have h := a.isLt
  unfold sign expo frac
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases c : a.toNat / 2 ^ 63 % 2 = 1
  · rw [decide_eq_true c]; simp only [Bool.toNat_true]; omega
  · rw [decide_eq_false c]; simp only [Bool.toNat_false]; omega

private theorem code_exact (f : BinaryFormat) (x : Rat) (c : Nat) (hc : c < f.top)
    (hs : size f c = absolute x) : (nearest f x).code = c := by
  have hstep := size_step f c
  have down : ¬ upper f (absolute x) c := by unfold upper; grind
  apply nearest_codes f (nearest_spec _ _) (s := candidate f x c (Nat.le_of_lt hc))
  apply bracket_nearest f _ c (by rw [hs]; exact Rat.le_refl)
    (by rw [← hs]; exact Rat.le_of_lt hstep) _ (fun _ => rfl)
  simp only [candidate, closer, ite_eq_right down, Nat.min_eq_left (Nat.le_of_lt hc)]

/-- Rounding the exact value of any finite nonzero double recovers all 64 bits. -/
theorem nearestDouble_exact (a : BitVec 64) (finite : expo a ≠ 2047) (nz : mag a ≠ 0) :
    nearestDouble (toRat a) = a := by
  let f := BinaryFormat.double
  let c := expo a * f.base + frac a
  have ht : frac a < 2^52 := (a.extractLsb' 0 52).isLt
  have he : expo a < 2^11 := (a.extractLsb' 52 11).isLt
  have hc : c < f.top := by
    change expo a * 2^52 + frac a < 2047 * 2^52
    omega
  have hu : units f c = mag a := units_fields f (expo a) (frac a) ht
  have hp : 0 < (mag a : Rat) * f.quantum :=
    Rat.mul_pos (natCast_lt_iff.mpr (Nat.pos_of_ne_zero nz)) (quantum_pos f)
  have h : size f c = absolute (toRat a) ∧ decide (toRat a < 0) = sign a := by
    rw [size, hu]
    change _ = absolute ((val a : Rat) * f.quantum) ∧ decide ((val a : Rat) * f.quantum < 0) = _
    unfold val absolute
    cases sign a <;> simp only [ite_true, Bool.false_eq_true, ite_false, Rat.intCast_neg,
      Rat.intCast_natCast, Rat.neg_mul, decide_eq_true_eq] <;> grind
  have top : f.top = 0x7FF0000000000000 := by decide +kernel
  apply BitVec.eq_of_toNat_eq
  change (pack64 (decide (toRat a < 0)) (nearest f (toRat a)).code).toNat = a.toNat
  rw [pack64_toNat, code_exact f _ c hc h.1, h.2, toNat_fields a,
    ← top, Nat.min_eq_left (Nat.le_of_lt hc), Nat.add_assoc]
  rfl

/-- Conversion preserves every integer of magnitude at most 2^53. -/
theorem toRat_doubleOfInt (n : Int) (h : n.natAbs ≤ 2^53) : toRat (doubleOfInt n) = (n : Rat) := by
  rw [toRat, doubleOfInt_exact n h, Rat.intCast_mul, Rat.intCast_pow, Rat.mul_assoc]
  change (n : Rat) * ((2 : Rat)^1074 * ((2 : Rat)^1074)⁻¹) = _
  rw [Rat.mul_inv_cancel _ (two_pow_ne _), Rat.mul_one]

/-- If a finite input fits after truncation, the instruction returns that integer in w bits. -/
theorem integerOfDouble_inRange (w : Nat) (unsigned : Bool) (a : BitVec 64)
    (finite : expo a ≠ 2047)
    (lo : intLower w unsigned ≤ truncateRat (toRat a))
    (hi : truncateRat (toRat a) ≤ intUpper w unsigned) :
    integerOfDouble w unsigned a = BitVec.ofInt w (truncateRat (toRat a)) := by
  simp [integerOfDouble, isNaN, isInf, finite, clampInt, Int.min_eq_left hi, Int.max_eq_right lo]

end IsaWitness.Release.Export.FpValue
end
