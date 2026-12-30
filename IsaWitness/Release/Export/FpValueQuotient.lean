/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueExact

/-! Rounding a quotient of two whole numbers up to 2^53 never carries it to the next whole number, because the quotient is at least 1/b away from it
and rounding moves a number by less. So dropping the fraction afterwards gives the exact answer: `integerOfDouble_div`. Beyond 2^53 this is false.
Nothing here speaks of the processor; the results are about `doubleDiv` and `doubleMul`. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
set_option autoImplicit false
set_option exponentiation.threshold 2200

/-- The distance to a double, in units of the least subnormal, times the denominator. -/
private theorem distance_scaled (a b : Nat) (hb : 0 < b) (m : Nat) :
    distance ((a : Rat) / b) (size .double m) * ((b : Rat) * (2 : Rat)^1074) =
      ((((a * 2^1074 : Nat) : Int) - ((b * units .double m : Nat) : Int)).natAbs : Rat) := by
  have hbr : (0 : Rat) < b := natCast_lt_iff.mpr hb
  have hG : (0 : Rat) < (2 : Rat)^1074 := Rat.pow_pos (by decide)
  have scaled : ((a : Rat) / b - size .double m) * ((b : Rat) * (2 : Rat)^1074) =
      ((((a * 2^1074 : Nat) : Int) - ((b * units .double m : Nat) : Int) : Int) : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_mul, cast_two_pow]
    change ((a : Rat) / b - (units .double m : Rat) * ((2 : Rat)^1074)⁻¹) * _ = _
    generalize (2 : Rat)^1074 = G at *
    generalize (units .double m : Rat) = u
    have h1 : (b : Rat) * (b : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have h2 : G * G⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    rw [Rat.div_def]
    grind
  have pos : (0 : Rat) < (b : Rat) * (2 : Rat)^1074 := Rat.mul_pos hbr hG
  generalize ((a * 2^1074 : Nat) : Int) - ((b * units .double m : Nat) : Int) = D at *
  generalize (b : Rat) * (2 : Rat)^1074 = K at *
  unfold distance
  generalize (a : Rat) / b - size .double m = y at *
  have side : y < 0 ↔ D < 0 := by
    rw [← Rat.intCast_lt_intCast, ← scaled]
    constructor
    · intro h
      have := Rat.mul_lt_mul_of_pos_right h pos
      simpa using this
    · intro h
      apply Classical.byContradiction; intro no
      have := Rat.mul_nonneg (Rat.not_lt.mp no) (Rat.le_of_lt pos)
      have z : ((0 : Int) : Rat) = 0 := rfl
      grind
  unfold absolute
  by_cases h : y < 0
  · rw [ite_eq_left h, Rat.neg_mul, scaled, ← Rat.intCast_neg, ← Rat.intCast_natCast, show ((D.natAbs : Int)) = -D by have := side.mp h; omega]
  · rw [ite_eq_right h, scaled, ← Rat.intCast_natCast, show ((D.natAbs : Int)) = D by have := mt side.mpr h; omega]

/-- The double nearest to a quotient that is not whole lies between the same two whole numbers. It can be the lower one, never the upper one. -/
private theorem quotient_between (a b n m : Nat) (hb : 0 < b) (small : b ≤ 2^53) (top : a ≤ 2^53) (lo : b * n < a) (hi : a < b * (n + 1))
    (best : Best .double ((a : Rat) / b) m) :
    n * 2^1074 ≤ units .double m ∧ units .double m < (n + 1) * 2^1074 := by
  have closest (j : Nat) (hj : j < BinaryFormat.double.top) :
      (((a * 2^1074 : Nat) : Int) - ((b * units .double m : Nat) : Int)).natAbs ≤
        (((a * 2^1074 : Nat) : Int) - ((b * units .double j : Nat) : Int)).natAbs := by
    have h := Rat.mul_le_mul_of_nonneg_right (best.2 j hj).1
      (Rat.le_of_lt (Rat.mul_pos (natCast_lt_iff.mpr hb) (Rat.pow_pos (by decide)) : (0 : Rat) < (b : Rat) * (2 : Rat)^1074))
    rw [distance_scaled a b hb, distance_scaled a b hb] at h
    exact Rat.natCast_le_natCast.mp h
  have hn : n < 2^53 := by
    have : 1 * n ≤ b * n := Nat.mul_le_mul_right n hb
    omega
  constructor
  · obtain ⟨c, hc, hu⟩ := integer_code n (by omega)
    have h := closest c hc
    rw [hu] at h
    apply Classical.byContradiction; intro no
    have l := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le no) hb
    have r := Nat.mul_lt_mul_of_pos_right lo (show 0 < 2^1074 from Nat.two_pow_pos _)
    rw [Nat.mul_assoc] at r
    have key (A B C : Nat) (h : ((A : Int) - (C : Int)).natAbs ≤ ((A : Int) - (B : Int)).natAbs) (l : C < B) (r : B < A) : False := by omega
    exact key _ _ _ h l r
  · obtain ⟨c, hc, hu⟩ := integer_code (n + 1) (by omega)
    apply Classical.byContradiction; intro no
    have cpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · rw [units_zero] at hu
        have := Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos 1074)
        omega
      · exact h
    obtain ⟨k, q, base, below, eq⟩ := has_grid .double (c - 1)
    have uc := grid .double k (q + 1) (by omega) (by omega)
    rw [show k * BinaryFormat.double.base + (q + 1) = c by omega, hu] at uc
    have h := closest (c - 1) (by omega)
    rw [eq, grid .double k q base (by omega)] at h
    have step : b * 2^k < 2 * 2^1074 := by
      by_cases hk : k ≤ 1021
      · have p : 2^k ≤ 2^1021 := Nat.pow_le_pow_right (by decide) hk
        have := Nat.mul_le_mul small p
        rw [← Nat.pow_add] at this
        change _ ≤ 2^1074 at this
        have := Nat.two_pow_pos 1074
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, k = 1022 + j := ⟨k - 1022, by omega⟩
        have large : 2^52 ≤ q := base.resolve_left (by omega)
        have cut : (n + 1) * 2^52 = (q + 1) * 2^j := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 1022)
          rw [Nat.mul_assoc, ← Nat.pow_add, show 52 + 1022 = 1074 from rfl, uc, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm j]
        have more := Nat.mul_lt_mul_of_pos_right (show 2^52 < q + 1 by omega) (Nat.two_pow_pos j)
        rw [← cut, Nat.mul_comm] at more
        have nj : 2^j ≤ n := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right more)
        have bj := Nat.mul_le_mul_left b nj
        have lt : b * 2^j < 2^53 := by omega
        have := Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos 1022)
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_comm j] at this
        have e : 2 * 2^1074 = 2^(53 + 1022) := by rw [show 53 + 1022 = 1074 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
        rw [e]; exact this
    have far := Nat.mul_le_mul_left b (Nat.le_of_not_lt no)
    have gap := Nat.mul_le_mul_right (2^1074) (show a + 1 ≤ b * (n + 1) from hi)
    rw [Nat.mul_assoc, Nat.succ_mul] at gap
    have split : b * ((n + 1) * 2^1074) = b * (q * 2^k) + b * 2^k := by rw [uc, Nat.succ_mul, Nat.mul_add]
    have p1 := Nat.mul_pos hb (Nat.two_pow_pos k)
    have key (A G N M Q S : Nat) (h : ((A : Int) - (M : Int)).natAbs ≤ ((A : Int) - (Q : Int)).natAbs) (gap : A + G ≤ N)
        (far : N ≤ M) (split : N = Q + S) (p1 : 0 < S) (step : S < 2 * G) : False := by omega
    exact key _ _ _ _ _ _ h gap far split p1 step

/-- A finite code with a sign: the fields give back its magnitude. -/
private theorem fields_pack (s : Bool) (c : Nat) (hc : c < BinaryFormat.double.top) :
    sign (pack64 s c) = s ∧ mag (pack64 s c) = units .double c ∧ expo (pack64 s c) ≠ 2047 := by
  have top : BinaryFormat.double.top = 0x7FF0000000000000 := by decide +kernel
  rw [top] at hc
  have bits : (pack64 s c).toNat = s.toNat * 2^63 + c := by rw [pack64_toNat, Nat.min_eq_left (Nat.le_of_lt hc)]
  refine ⟨?_, ?_, ?_⟩
  · rw [sign, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, bits]
    cases s <;> simp <;> omega
  · unfold mag expo frac
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero]
    rw [show (s.toNat * 2^63 + c) / 2^52 % 2^11 = c / 2^52 by omega,
      show (s.toNat * 2^63 + c) % 2^52 = c % 2^52 by omega]
    rfl
  · unfold expo
    rw [BitVec.extractLsb'_toNat, bits, Nat.shiftRight_eq_div_pow]
    omega

private theorem floor_eq (r : Rat) (z : Int) (lo : (z : Rat) ≤ r) (hi : r < ((z + 1 : Int) : Rat)) : r.floor = z := by
  have a := Rat.le_floor_iff.mpr lo
  have b : r.floor < z + 1 := Rat.intCast_lt_intCast.mp (Std.lt_of_le_of_lt (Rat.floor_le r) hi)
  omega

/-- The fraction is dropped toward zero, for both signs. -/
private theorem truncate_between (r : Rat) (n : Nat) (lo : (n : Rat) ≤ r) (hi : r < ((n + 1 : Nat) : Rat)) :
    truncateRat r = n ∧ truncateRat (-r) = -(n : Int) := by
  have up : r.floor = (n : Int) := floor_eq r n (by rw [Rat.intCast_natCast]; exact lo)
    (by rw [show (n : Int) + 1 = ((n + 1 : Nat) : Int) from rfl, Rat.intCast_natCast]; exact hi)
  constructor
  · unfold truncateRat
    rw [up, ite_eq_right (by omega)]
  · by_cases e : r = n
    · have down : (-r).floor = -(n : Int) := by rw [e, ← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.floor_intCast]
      unfold truncateRat
      rw [down, ite_eq_right]
      intro h
      apply h.1
      rw [e, Rat.intCast_neg, Rat.intCast_natCast]
      grind
    · have down : (-r).floor = -(n : Int) - 1 := by
        apply floor_eq
        · rw [Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_natCast]
          rw [Rat.natCast_add] at hi
          have o : ((1 : Nat) : Rat) = 1 := rfl
          have o' : ((1 : Int) : Rat) = 1 := rfl
          grind
        · rw [show -(n : Int) - 1 + 1 = -(n : Int) by omega, Rat.intCast_neg, Rat.intCast_natCast]
          grind
      unfold truncateRat
      rw [down, ite_eq_left]
      · omega
      · refine ⟨?_, by omega⟩
        rw [Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_natCast]
        rw [Rat.natCast_add] at hi
        have o : ((1 : Nat) : Rat) = 1 := rfl
        have o' : ((1 : Int) : Rat) = 1 := rfl
        grind

/-- A quotient that is not whole: positive or negative, rounding and then dropping the fraction gives the whole number toward zero. -/
private theorem rounded_quotient (a b n : Nat) (hb : 0 < b) (small : b ≤ 2^53) (top : a ≤ 2^53) (lo : b * n < a) (hi : a < b * (n + 1)) (x : Rat)
    (hx : absolute x = (a : Rat) / b) :
    expo (nearestDouble x) ≠ 2047 ∧ truncateRat (toRat (nearestDouble x)) = if x < 0 then -(n : Int) else n := by
  have hbr : (0 : Rat) < b := natCast_lt_iff.mpr hb
  have below : absolute x < limit .double := by
    obtain ⟨c, hc, hu⟩ := integer_code (2^53) (Nat.le_refl _)
    refine Std.lt_of_le_of_lt ?_ (Std.lt_of_le_of_lt (size_le .double (show c ≤ BinaryFormat.double.top - 1 by omega)) (limit_bounds .double).1)
    have one : size .double c = ((2^53 : Nat) : Rat) := by
      rw [size, hu, Rat.natCast_mul, cast_two_pow 1074, Rat.mul_assoc]
      change _ * ((2 : Rat)^1074 * ((2 : Rat)^1074)⁻¹) = _
      rw [Rat.mul_inv_cancel _ (two_pow_ne _), Rat.mul_one]
    rw [one, hx]
    apply Rat.not_lt.mp
    intro h
    have g := Rat.mul_lt_mul_of_pos_right h hbr
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (b : Rat)⁻¹, Rat.mul_inv_cancel (b : Rat) (by grind), Rat.mul_one, ← Rat.natCast_mul] at g
    have := natCast_lt_iff.mp g
    have := Nat.le_mul_of_pos_right (2^53) hb
    omega
  have best := best_of_nearest .double (nearest_spec .double x) below
  rw [hx] at best
  obtain ⟨l, u⟩ := quotient_between a b n _ hb small top lo hi best
  have shape : nearestDouble x = pack64 (decide (x < 0)) (nearest .double x).code := rfl
  obtain ⟨sg, mg, fin⟩ := fields_pack (decide (x < 0)) _ best.1
  rw [← shape] at sg mg fin
  refine ⟨fin, ?_⟩
  have hG : (0 : Rat) < (2 : Rat)^1074 := Rat.pow_pos (by decide)
  have inv : (2 : Rat)^1074 * ((2 : Rat)^1074)⁻¹ = 1 := Rat.mul_inv_cancel _ (two_pow_ne _)
  have qpos : (0 : Rat) < ((2 : Rat)^1074)⁻¹ := Rat.inv_pos.mpr hG
  have L : (n : Rat) ≤ size .double (nearest .double x).code := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr l) (Rat.le_of_lt qpos)
    rw [Rat.natCast_mul, cast_two_pow, Rat.mul_assoc, inv, Rat.mul_one] at this
    exact this
  have U : size .double (nearest .double x).code < ((n + 1 : Nat) : Rat) := by
    have := Rat.mul_lt_mul_of_pos_right (natCast_lt_iff.mpr u) qpos
    rw [Rat.natCast_mul, cast_two_pow, Rat.mul_assoc, inv, Rat.mul_one] at this
    exact this
  obtain ⟨T, T'⟩ := truncate_between _ n L U
  have value : toRat (nearestDouble x) = if x < 0 then -size .double (nearest .double x).code else size .double (nearest .double x).code := by
    unfold toRat val size
    rw [sg, mg]
    by_cases h : x < 0
    · simp only [h, decide_true, ite_true, Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, Rat.intCast_natCast]
  rw [value]
  split
  · exact T'
  · exact T

/-- The double of a whole number up to 2^53 is finite, holds this number, and is a zero only for 0. -/
theorem whole_double (c : Int) (small : c.natAbs ≤ 2^53) :
    expo (doubleOfInt c) ≠ 2047 ∧ toRat (doubleOfInt c) = c ∧ isDoubleZero (doubleOfInt c) = decide (c = 0) := by
  have v := doubleOfInt_exact c small
  have m : mag (doubleOfInt c) = c.natAbs * 2^1074 := by
    have := congrArg Int.natAbs v
    rw [Int.natAbs_mul] at this
    unfold val at this
    split at this <;> simpa using this
  refine ⟨?_, toRat_doubleOfInt c small, ?_⟩
  · intro inf
    have big : 2^52 * 2^2046 ≤ mag (doubleOfInt c) := by
      unfold mag
      rw [inf]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    rw [m, ← Nat.pow_add] at big
    have le := Nat.mul_le_mul_right (2^1074) small
    rw [← Nat.pow_add] at le
    exact absurd (Nat.le_trans big le) (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
  · unfold isDoubleZero
    rw [m]
    apply decide_eq_decide.mpr
    rw [Nat.mul_eq_zero, Int.natAbs_eq_zero]
    exact ⟨fun h => h.resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _)), Or.inl⟩

private theorem quotient_signs (a b : Int) (az : a ≠ 0) (nz : b ≠ 0) :
    absolute ((a : Rat) / b) = (a.natAbs : Rat) / b.natAbs ∧ ((a : Rat) / b < 0 ↔ (a < 0 ↔ 0 < b)) := by
  have hp : (0 : Rat) < (a.natAbs : Rat) := natCast_lt_iff.mpr (Int.natAbs_pos.mpr az)
  have hq : (0 : Rat) < (b.natAbs : Rat) := natCast_lt_iff.mpr (Int.natAbs_pos.mpr nz)
  have pos : (0 : Rat) < (a.natAbs : Rat) / b.natAbs := by rw [Rat.div_def]; exact Rat.mul_pos hp (Rat.inv_pos.mpr hq)
  have cast (z : Int) : (z : Rat) = if z < 0 then -(z.natAbs : Rat) else z.natAbs := by
    split
    · rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; exact congrArg _ (by omega)
    · rw [← Rat.intCast_natCast]; exact congrArg _ (by omega)
  rw [cast a, cast b]
  have n1 (x y : Rat) : -x / y = -(x / y) := by rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
  generalize (a.natAbs : Rat) = p at *
  generalize (b.natAbs : Rat) = q at *
  have n2 (x : Rat) : x / -q = -(x / q) := by grind
  by_cases h : a < 0 <;> by_cases k : b < 0 <;> simp only [h, k, ite_true, ite_false, n1, n2, Rat.neg_neg] <;> unfold absolute <;>
    refine ⟨by grind, ?_⟩ <;> constructor <;> intro z
  all_goals first | omega | grind

/-- The double nearest to a quotient of two whole numbers up to 2^53, without its fraction, is the exact quotient without its fraction. -/
theorem truncate_quotient (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) (nz : b ≠ 0) :
    expo (nearestDouble ((a : Rat) / b)) ≠ 2047 ∧ truncateRat (toRat (nearestDouble ((a : Rat) / b))) = a.tdiv b := by
  have bz : (b : Rat) ≠ 0 := by intro h; exact nz (Rat.intCast_eq_zero_iff.mp h)
  by_cases whole : b ∣ a
  · obtain ⟨c, rfl⟩ := whole
    have e : ((b * c : Int) : Rat) / b = (c : Rat) := by
      rw [Rat.intCast_mul, Rat.div_def, Rat.mul_comm (b : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ bz, Rat.mul_one]
    have small : c.natAbs ≤ 2^53 := by
      rw [Int.natAbs_mul] at ha
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nz)) ha
    rw [e, Int.mul_tdiv_cancel_left _ nz]
    refine ⟨?_, ?_⟩
    · exact (whole_double c small).1
    · change truncateRat (toRat (doubleOfInt c)) = c
      rw [toRat_doubleOfInt c small]
      unfold truncateRat
      rw [Rat.floor_intCast, ite_eq_right]
      intro h
      apply h.1
      grind
  · have hp : 0 < b.natAbs := Int.natAbs_pos.mpr nz
    have rem : a.natAbs % b.natAbs ≠ 0 := by
      intro h
      exact whole (Int.natAbs_dvd_natAbs.mp (Nat.dvd_of_mod_eq_zero h))
    have parts := Nat.div_add_mod a.natAbs b.natAbs
    have less := Nat.mod_lt a.natAbs hp
    have az : a ≠ 0 := by intro h; subst h; exact whole (Int.dvd_zero b)
    have abs : absolute ((a : Rat) / b) = (a.natAbs : Rat) / b.natAbs ∧ ((a : Rat) / b < 0 ↔ (a < 0 ↔ 0 < b)) := by
      exact quotient_signs a b az nz
    obtain ⟨h1, h2⟩ := rounded_quotient a.natAbs b.natAbs (a.natAbs / b.natAbs) hp hb ha (by omega) (by rw [Nat.mul_add]; omega) _ abs.1
    refine ⟨h1, h2.trans ?_⟩
    have e := abs.2
    rcases Int.natAbs_eq a with x | x <;> rcases Int.natAbs_eq b with y | y <;> generalize a.natAbs = p at * <;> generalize b.natAbs = q at * <;> subst x <;> subst y
    · rw [ite_eq_right (by rw [e]; omega)]; rfl
    · rw [ite_eq_left (by rw [e]; omega), Int.tdiv_neg]; rfl
    · rw [ite_eq_left (by rw [e]; omega), Int.neg_tdiv]; rfl
    · rw [ite_eq_right (by rw [e]; omega), Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]; rfl

private theorem not_special (a : BitVec 64) (f : expo a ≠ 2047) : isNaN a = false ∧ isInf a = false := by
  simp [isNaN, isInf, f]

/-- `(long)(x / y)` for two doubles that hold whole numbers up to 2^53: exactly the whole quotient, rounded toward zero as C does it for integers. -/
theorem integerOfDouble_div (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) (nz : b ≠ 0) :
    integerOfDouble 64 false (doubleDiv (doubleOfInt a) (doubleOfInt b)) = BitVec.ofInt 64 (a.tdiv b) := by
  obtain ⟨fa, ma, za⟩ := whole_double a ha
  obtain ⟨fb, mb, zb⟩ := whole_double b hb
  have nb : isDoubleZero (doubleOfInt b) = false := by rw [zb]; exact decide_eq_false nz
  unfold doubleDiv
  simp only [(not_special _ fa).1, (not_special _ fb).1, (not_special _ fa).2, (not_special _ fb).2, nb, Bool.or_false, Bool.and_false, Bool.false_eq_true, ite_false]
  by_cases h : a = 0
  · subst h
    rw [show isDoubleZero (doubleOfInt 0) = true by rw [za]; rfl, ite_eq_left rfl, Int.zero_tdiv]
    cases (sign (doubleOfInt 0) != sign (doubleOfInt b)) <;> decide +kernel
  · rw [show isDoubleZero (doubleOfInt a) = false by rw [za]; exact decide_eq_false h]
    simp only [Bool.false_eq_true, ite_false]
    rw [ma, mb]
    obtain ⟨fin, eq⟩ := truncate_quotient a b ha hb nz
    have size : (a.tdiv b).natAbs ≤ 2^53 := by
      rw [Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_self _ _) ha
    rw [integerOfDouble_inRange 64 false _ fin (by rw [eq]; change -(2^63 : Int) ≤ _; omega) (by rw [eq]; change _ ≤ (2^63 : Int) - 1; omega), eq]

/-- The product of two whole numbers, neither of them 0, is exact as long as it is at most 2^53 in size. -/
theorem doubleMul_ofInt (a b : Int) (az : a ≠ 0) (bz : b ≠ 0) (h : (a * b).natAbs ≤ 2^53) :
    doubleMul (doubleOfInt a) (doubleOfInt b) = doubleOfInt (a * b) := by
  rw [Int.natAbs_mul] at h
  obtain ⟨fa, ma, za⟩ := whole_double a (Nat.le_trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr bz)) h)
  obtain ⟨fb, mb, zb⟩ := whole_double b (Nat.le_trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr az)) h)
  rw [decide_eq_false az] at za
  rw [decide_eq_false bz] at zb
  unfold doubleMul
  simp only [(not_special _ fa).1, (not_special _ fb).1, (not_special _ fa).2, (not_special _ fb).2, za, zb, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, ite_false]
  rw [ma, mb, ← Rat.intCast_mul]
  rfl

end IsaWitness.Release.Export.FpValue
end
