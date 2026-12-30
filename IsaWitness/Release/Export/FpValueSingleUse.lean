/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
public import IsaWitness.Release.Export.FpValueSingleRound
public import IsaWitness.Release.Export.FpValueSingleOperands

/-! Integers through 2^24 are exact. Widening preserves every finite value.
Converting back preserves all bits of every non-NaN input.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
set_option exponentiation.threshold 1074

open FpValue (BinaryFormat units units_fields units_zero grid top_pos size absolute
  nearest size_step upper nearest_codes nearest_spec candidate bracket_nearest closer
  cast_two_pow two_pow_ne quantum_pos natCast_lt_iff)

/-- Every natural number through 2^24 has a finite code with exactly that magnitude. -/
private theorem integer_code (a : Nat) (h : a ≤ 2^24) :
    ∃ c < BinaryFormat.single.top, units .single c = a * 2^149 := by
  by_cases z : a = 0
  · subst a; exact ⟨0, top_pos _, (units_zero _).trans (Nat.zero_mul _).symm⟩
  have range : ∃ t ≤ 23, 2^t ≤ a ∧ a ≤ 2^(t+1) := by
    rcases Nat.le_total a.log2 23 with l | l
    · exact ⟨_, l, Nat.log2_self_le z, Nat.le_of_lt Nat.lt_log2_self⟩
    · exact ⟨23, Nat.le_refl _, Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (Nat.log2_self_le z), h⟩
  obtain ⟨t, ht, lo, hi⟩ := range
  have l := Nat.mul_le_mul_right (2^(23-t)) lo
  have u := Nat.mul_le_mul_right (2^(23-t)) hi
  rw [← Nat.pow_add, show t+(23-t) = 23 by omega] at l
  rw [← Nat.pow_add, show t+1+(23-t) = 24 by omega] at u
  refine ⟨(126+t)*2^23+a*2^(23-t), ?_, (grid .single (126+t) (a*2^(23-t)) (.inr l) u).trans ?_⟩
  · change _ < 255*2^23; omega
  · rw [Nat.mul_assoc, ← Nat.pow_add, show 23-t+(126+t) = 149 by omega]

private theorem code_exact (f : BinaryFormat) (x : Rat) (c : Nat) (hc : c < f.top)
    (hs : size f c = absolute x) : (nearest f x).code = c := by
  have hstep := size_step f c
  have down : ¬ upper f (absolute x) c := by unfold upper; grind
  apply nearest_codes f (nearest_spec _ _) (s := candidate f x c (Nat.le_of_lt hc))
  apply bracket_nearest f _ c (by rw [hs]; exact Rat.le_refl)
    (by rw [← hs]; exact Rat.le_of_lt hstep) _ (fun _ => rfl)
  simp only [candidate, closer, ite_eq_right down, Nat.min_eq_left (Nat.le_of_lt hc)]

/-- Integers through 2^24 in magnitude are exact, measured in units of the least subnormal. -/
private theorem integer_fields (n : Int) (h : n.natAbs ≤ 2^24) :
    expo (floatOfInt n) ≠ 255 ∧ val (floatOfInt n) = n * 2^149 := by
  let f := BinaryFormat.single
  obtain ⟨c, hc, hu⟩ := integer_code n.natAbs h
  change c < f.top at hc
  have hs : size f c = absolute (n : Rat) := by
    rw [size, hu, Rat.natCast_mul, cast_two_pow, Rat.mul_assoc]
    change (n.natAbs : Rat) * (2^149 * ((2 : Rat)^149)⁻¹) = _
    rw [Rat.mul_inv_cancel _ (two_pow_ne _), Rat.mul_one, ← Rat.intCast_natCast]
    unfold absolute
    split <;> rename_i e <;> rw [← Rat.intCast_zero, Rat.intCast_lt_intCast] at e
    · rw [← Rat.intCast_neg, show (n.natAbs : Int) = -n by omega]
    · rw [show (n.natAbs : Int) = n by omega]
  have eq := code_exact f _ c hc hs
  have top := single_top
  let b := decide ((n : Rat) < 0)
  have bits : (floatOfInt n).toNat = b.toNat * 2^31 + c := by
    change (pack32 b (nearest f (n : Rat)).code).toNat = _
    rw [pack32_toNat, eq, ← top, Nat.min_eq_left (Nat.le_of_lt hc)]
  rw [top] at hc
  constructor
  · rw [expo, BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow]
    omega
  have sg : sign (floatOfInt n) = b := by
    rw [sign, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, bits]
    cases b <;> simp <;> omega
  have magEq : mag (floatOfInt n) = n.natAbs * 2^149 := by
    unfold mag expo frac
    rw [← hu, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero]
    rw [show (b.toNat * 2^31 + c) / 2^23 % 2^8 = c / 2^23 by omega,
      show (b.toNat * 2^31 + c) % 2^23 = c % 2^23 by omega]
    rfl
  rw [val, sg, magEq, Int.natCast_mul, Int.natCast_pow]
  simp only [b, decide_eq_true_eq, ← Rat.intCast_zero, Rat.intCast_lt_intCast]
  change (if n < 0 then -((n.natAbs : Int) * 2^149) else (n.natAbs : Int) * 2^149) = _
  split <;> (try rw [← Int.neg_mul]) <;> exact congrArg (· * (2^149 : Int)) (by omega)

/-- The float of a small whole number is finite. -/
theorem floatOfInt_finite (n : Int) (h : n.natAbs ≤ 2^24) :
    expo (floatOfInt n) ≠ 255 := (integer_fields n h).1

/-- The exact value in steps of 2^(-149) includes both endpoints of the range. -/
theorem floatOfInt_exact (n : Int) (h : n.natAbs ≤ 2^24) :
    val (floatOfInt n) = n * 2^149 := (integer_fields n h).2

private theorem toNat_fields (a : BitVec 32) :
    a.toNat = (sign a).toNat * 2 ^ 31 + expo a * 2 ^ 23 + frac a := by
  have h := a.isLt
  unfold sign expo frac
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases c : a.toNat / 2 ^ 31 % 2 = 1
  · rw [decide_eq_true c]; simp only [Bool.toNat_true]; omega
  · rw [decide_eq_false c]; simp only [Bool.toNat_false]; omega

private theorem value_sign (a : BitVec 32) (nz : mag a ≠ 0) :
    (mag a : Rat) * BinaryFormat.single.quantum = absolute (toRat a) ∧
    decide (toRat a < 0) = sign a := by
  have hp : 0 < (mag a : Rat) * BinaryFormat.single.quantum :=
    Rat.mul_pos (natCast_lt_iff.mpr (Nat.pos_of_ne_zero nz)) (quantum_pos _)
  unfold toRat val absolute
  cases sign a <;> simp only [ite_true, Bool.false_eq_true, ite_false, Rat.intCast_neg,
    Rat.intCast_natCast, Rat.neg_mul, decide_eq_true_eq] <;> grind

/-- Rounding the exact value of any finite nonzero float recovers all 32 bits. -/
theorem nearestFloat_exact (a : BitVec 32) (finite : expo a ≠ 255) (nz : mag a ≠ 0) :
    nearestFloat (toRat a) = a := by
  let f := BinaryFormat.single
  let c := expo a * f.base + frac a
  have ht : frac a < 2^23 := (a.extractLsb' 0 23).isLt
  have he : expo a < 2^8 := (a.extractLsb' 23 8).isLt
  have hc : c < f.top := by
    change expo a * 2^23 + frac a < 255 * 2^23
    omega
  have hu : units f c = mag a := units_fields f (expo a) (frac a) ht
  have h : size f c = absolute (toRat a) ∧ decide (toRat a < 0) = sign a := by
    rw [size, hu]
    exact value_sign a nz
  have top := single_top
  apply BitVec.eq_of_toNat_eq
  change (pack32 (decide (toRat a < 0)) (nearest f (toRat a)).code).toNat = a.toNat
  rw [pack32_toNat, code_exact f _ c hc h.1, h.2, toNat_fields a,
    ← top, Nat.min_eq_left (Nat.le_of_lt hc), Nat.add_assoc]
  rfl

/-- Conversion preserves every integer of magnitude at most 2^24. -/
theorem toRat_floatOfInt (n : Int) (h : n.natAbs ≤ 2^24) : toRat (floatOfInt n) = (n : Rat) := by
  rw [toRat, floatOfInt_exact n h, Rat.intCast_mul, Rat.intCast_pow, Rat.mul_assoc]
  change (n : Rat) * ((2 : Rat)^149 * ((2 : Rat)^149)⁻¹) = _
  rw [Rat.mul_inv_cancel _ (two_pow_ne _), Rat.mul_one]

private theorem fields_pack (s : Bool) (c : Nat) (hc : c < BinaryFormat.double.top) :
    FpValue.sign (FpValue.pack64 s c) = s ∧ FpValue.mag (FpValue.pack64 s c) = units .double c ∧ FpValue.expo (FpValue.pack64 s c) ≠ 2047 := by
  have top : BinaryFormat.double.top = 0x7FF0000000000000 := by decide +kernel
  rw [top] at hc
  have bits : (FpValue.pack64 s c).toNat = s.toNat * 2^63 + c := by rw [FpValue.pack64_toNat, Nat.min_eq_left (Nat.le_of_lt hc)]
  refine ⟨?_, ?_, ?_⟩
  · rw [FpValue.sign, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, bits]
    cases s <;> simp <;> omega
  · unfold FpValue.mag FpValue.expo FpValue.frac
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero]
    rw [show (s.toNat * 2^63 + c) / 2^52 % 2^11 = c / 2^52 by omega,
      show (s.toNat * 2^63 + c) % 2^52 = c % 2^52 by omega]
    rfl
  · unfold FpValue.expo
    rw [BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow]
    omega

/-- A nonzero float has a short significand even if it is subnormal. -/
private theorem components (a : BitVec 32) (fin : expo a ≠ 255) (nz : mag a ≠ 0) :
    ∃ q k : Nat, 0 < q ∧ q < 2^24 ∧ k ≤ 253 ∧ mag a = q * 2^k := by
  have ht : frac a < 2^23 := (a.extractLsb' 0 23).isLt
  have he : expo a < 2^8 := (a.extractLsb' 23 8).isLt
  unfold mag at nz ⊢
  split <;> rename_i e
  · rw [ite_eq_left e] at nz
    exact ⟨frac a, 0, by omega, by omega, by decide, by simp⟩
  · exact ⟨2^23 + frac a, expo a - 1, by omega, by omega, by omega, rfl⟩

/-- Align the leading bit with bit 52 and count in double units of 2^(-1074). -/
private theorem wide_code (a : BitVec 32) (fin : expo a ≠ 255) (nz : mag a ≠ 0) :
    ∃ c < BinaryFormat.double.top, units .double c = mag a * 2^925 := by
  obtain ⟨q,k,pos,small,low,eq⟩ := components a fin nz
  let t := q.log2
  have lo : 2^t ≤ q := Nat.log2_self_le (by omega)
  have hi : q < 2^(t+1) := Nat.lt_log2_self
  have ht : t < 24 := by
    by_cases h : t < 24
    · exact h
    have : 2^24 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have l := Nat.mul_le_mul_right (2^(52-t)) lo
  have u := Nat.mul_le_mul_right (2^(52-t)) (Nat.le_of_lt hi)
  rw [← Nat.pow_add, show t+(52-t) = 52 by omega] at l
  rw [← Nat.pow_add, show t+1+(52-t) = 53 by omega] at u
  refine ⟨(873+k+t)*2^52 + q*2^(52-t), ?_,
    (grid .double (873+k+t) (q*2^(52-t)) (.inr l) u).trans ?_⟩
  · change _ < 2047*2^52
    omega
  · rw [eq, Nat.mul_assoc, Nat.mul_assoc q (2^k), ← Nat.pow_add, ← Nat.pow_add,
      show 52-t+(873+k+t) = k+925 by omega]

private theorem wide_scale (m : Nat) :
    ((m * 2^925 : Nat) : Rat) * BinaryFormat.double.quantum =
    (m : Rat) * BinaryFormat.single.quantum := by
  rw [Rat.natCast_mul, cast_two_pow, Rat.mul_assoc]
  change (m : Rat) * (2^925 * ((2 : Rat)^1074)⁻¹) = (m : Rat) * ((2 : Rat)^149)⁻¹
  rw [show (1074 : Nat) = 925 + 149 from rfl, FpValue.pow_add']
  have h := two_pow_ne 925
  have j := two_pow_ne 149
  generalize (2 : Rat)^925 = u at *
  generalize (2 : Rat)^149 = v at *
  grind

private theorem wide_nonzero (a : BitVec 32) (fin : expo a ≠ 255) (nz : mag a ≠ 0) :
    FpValue.expo (floatToDouble a) ≠ 2047 ∧ FpValue.mag (floatToDouble a) ≠ 0 ∧
    FpValue.toRat (floatToDouble a) = toRat a := by
  obtain ⟨c,hc,hu⟩ := wide_code a fin nz
  obtain ⟨absval,sg⟩ := value_sign a nz
  have hs : size .double c = absolute (toRat a) := by rw [size, hu, wide_scale, absval]
  have bits : floatToDouble a = FpValue.pack64 (sign a) c := by
    simp only [floatToDouble, isNaN, isInf, isFloatZero, beq_eq_false_iff_ne.mpr fin,
      Bool.false_and, decide_eq_false nz, Bool.false_eq_true, ite_false]
    change FpValue.pack64 (decide (toRat a < 0)) (nearest .double (toRat a)).code = _
    rw [sg, code_exact _ _ c hc hs]
  rw [bits]
  obtain ⟨s,m,e⟩ := fields_pack (sign a) c hc
  refine ⟨e, ?_, ?_⟩
  · rw [m, hu]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero nz) (Nat.two_pow_pos _))
  · unfold FpValue.toRat FpValue.val toRat val
    rw [s, m, hu]
    cases sign a <;> simp only [Bool.false_eq_true, ite_true, ite_false,
      Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul, wide_scale]

private theorem zero_bits (a : BitVec 32) (h : mag a = 0) :
    a = 0#32 ∨ a = signBit := by
  obtain ⟨e,f⟩ := (mag_zero a).mp h
  have n := toNat_fields a
  rw [e, f] at n
  cases s : sign a
  · left
    apply BitVec.eq_of_toNat_eq
    rw [n, s]
    rfl
  · right
    apply BitVec.eq_of_toNat_eq
    rw [n, s]
    rfl

private theorem infinity_bits (a : BitVec 32) (e : expo a = 255) (n : isNaN a = false) :
    a = pack32 false BinaryFormat.single.top ∨ a = pack32 true BinaryFormat.single.top := by
  have f : frac a = 0 := by simpa [isNaN, e] using n
  have t := toNat_fields a
  rw [e, f] at t
  cases s : sign a
  · left
    apply BitVec.eq_of_toNat_eq
    rw [t, s]
    decide +kernel
  · right
    apply BitVec.eq_of_toNat_eq
    rw [t, s]
    decide +kernel

/-- Every finite float widens to a finite double with exactly the same value. -/
theorem floatToDouble_exact (a : BitVec 32) (finite : expo a ≠ 255) :
    FpValue.expo (floatToDouble a) ≠ 2047 ∧ FpValue.toRat (floatToDouble a) = toRat a := by
  by_cases z : mag a = 0
  · rcases zero_bits a z with rfl | rfl <;> decide +kernel
  obtain ⟨e,_,v⟩ := wide_nonzero a finite z
  exact ⟨e,v⟩

/-- Widening then narrowing restores every non-NaN bit pattern, including signed zeros and infinities. -/
theorem doubleToFloat_floatToDouble (a : BitVec 32) (n : isNaN a = false) :
    doubleToFloat (floatToDouble a) = a := by
  by_cases e : expo a = 255
  · rcases infinity_bits a e n with rfl | rfl <;> decide +kernel
  by_cases z : mag a = 0
  · rcases zero_bits a z with rfl | rfl <;> decide +kernel
  obtain ⟨fin,nz,v⟩ := wide_nonzero a e z
  simp only [doubleToFloat, FpValue.isNaN, FpValue.isInf, FpValue.isDoubleZero,
    beq_eq_false_iff_ne.mpr fin, Bool.false_and, decide_eq_false nz, Bool.false_eq_true,
    ite_false, v, nearestFloat_exact a e z]

end IsaWitness.Release.Export.FpValueSingle
end
