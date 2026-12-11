/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.NormalizeBounds
public import IsaWitness.Std.Forms.ScalarFP.RationalBounds.Defs
import all IsaWitness.Std.Forms.ScalarFP.RationalBounds.Defs

@[expose] public section

/-! Magnitude of finite scalar FP values represented as signed integer ratios. -/
open Sail Sail.SailReal
open IsaWitness.Std.RealLaws
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

variable {R : Type} [SailReal R] [Laws R]

-- CORE: integer ratio bounds survive interpretation in every lawful real carrier.

theorem ratio_neg (numerator denominator : Int) :
    (ratio (-numerator) denominator : R) = neg (ratio numerator denominator) := by
  rw [ratio, ofInt_neg, neg_mul]
  rfl

theorem ratio_cancel (numerator denominator : Int) (positive : 0 < denominator) :
    mul (ofInt denominator) (ratio numerator denominator : R) = ofInt numerator := by
  have h := pos_ne_zero (ofInt_lt_of_lt (R := R) positive)
  rw [ratio, mul_rotate, Laws.mul_inv _ h, Laws.mul_one]

theorem ratio_zero (denominator : Int) : (ratio 0 denominator : R) = SailReal.zero := by
  exact zero_mul _

theorem ratio_one (x : Int) (hx : 0 < x) : (ratio x x : R) = one :=
  Laws.mul_inv _ (pos_ne_zero (ofInt_lt_of_lt (R := R) hx))

theorem ratio_add (a b c d : Int) (hb : 0 < b) (hd : 0 < d) :
    add (ratio a b : R) (ratio c d) = ratio (a * d + c * b) (b * d) := by
  have hbD := Int.mul_pos hb hd
  apply mul_cancel_left (c := (ofInt (b * d) : R))
    (pos_ne_zero (ofInt_lt_of_lt (R := R) hbD))
  rw [Laws.mul_add, ratio_cancel _ _ hbD, Laws.ofInt_mul, Laws.ofInt_add,
    Laws.ofInt_mul a d, Laws.ofInt_mul c b]
  have left : mul (mul (ofInt b) (ofInt d)) (ratio a b : R) = mul (ofInt a) (ofInt d) := by
    rw [Laws.mul_comm (ofInt b) (ofInt d), Laws.mul_assoc, ratio_cancel _ _ hb, Laws.mul_comm]
  have right : mul (mul (ofInt b) (ofInt d)) (ratio c d : R) = mul (ofInt c) (ofInt b) := by
    rw [Laws.mul_assoc, ratio_cancel _ _ hd, Laws.mul_comm]
  rw [left, right]

theorem ratio_mul (a b c d : Int) (hb : 0 < b) (hd : 0 < d) :
    mul (ratio a b : R) (ratio c d) = ratio (a * c) (b * d) := by
  unfold ratio
  rw [Laws.ofInt_mul, Laws.ofInt_mul, inv_mul
    (pos_ne_zero (ofInt_lt_of_lt (R := R) hb)) (pos_ne_zero (ofInt_lt_of_lt (R := R) hd))]
  rw [Laws.mul_assoc, mul_rotate (inv (ofInt b)), ← Laws.mul_assoc (ofInt a)]

theorem ratio_pos (numerator denominator : Int) (hn : 0 < numerator) (hd : 0 < denominator) :
    lt (SailReal.zero : R) (ratio numerator denominator) = true :=
  mul_pos (ofInt_lt_of_lt hn) (inv_pos (ofInt_lt_of_lt hd))

theorem ratio_reciprocal (numerator denominator : Int) (hn : 0 < numerator) (hd : 0 < denominator) :
    inv (ratio numerator denominator : R) = ratio denominator numerator := by
  have h := pos_ne_zero (ratio_pos (R := R) numerator denominator hn hd)
  apply mul_cancel_left h
  rw [Laws.mul_inv _ h, ratio_mul _ _ _ _ hd hn, Int.mul_comm denominator numerator]
  exact (ratio_one _ (Int.mul_pos hn hd)).symm

theorem ratio_lower (numerator denominator : Int) (limit : Nat) (hn : 0 < numerator)
    (hd : 0 < denominator) (hden : denominator ≤ ((2 ^ limit : Nat) : Int)) :
    le one (mul (ratio numerator denominator : R) (twoPower limit)) = true := by
  have pos := ofInt_lt_of_lt (R := R) hd
  apply mul_le_left_cancel pos
  rw [Laws.mul_one, ← Laws.mul_assoc, ratio_cancel _ _ hd]
  have hscale : (twoPower limit : R) = ofInt ((2 ^ limit : Nat) : Int) := rfl
  rw [hscale, ← Laws.ofInt_mul]
  apply ofInt_le_of_le
  have scale : 0 ≤ ((2 ^ limit : Nat) : Int) := Int.natCast_nonneg _
  have times := Int.mul_le_mul_of_nonneg_right (show 1 ≤ numerator by omega) scale
  exact Int.le_trans hden (by simpa using times)

theorem ratio_upper (numerator denominator : Int) (limit : Nat)
    (hd : 0 < denominator) (hnum : numerator < ((2 ^ (limit + 1) : Nat) : Int)) :
    lt (ratio numerator denominator : R) (twoPower (limit + 1)) = true := by
  have pos := ofInt_lt_of_lt (R := R) hd
  apply mul_lt_left_cancel pos
  rw [ratio_cancel _ _ hd]
  have hscale : (twoPower (limit + 1) : R) = ofInt ((2 ^ (limit + 1) : Nat) : Int) := rfl
  rw [hscale, ← Laws.ofInt_mul]
  apply ofInt_lt_of_lt
  have scale : 0 ≤ ((2 ^ (limit + 1) : Nat) : Int) := Int.natCast_nonneg _
  have times := Int.mul_le_mul_of_nonneg_right (show 1 ≤ denominator by omega) scale
  exact Int.lt_of_lt_of_le hnum (by simpa using times)

theorem normalize_ratio (exponent numerator denominator : Int) (limit : Nat)
    (fits : limit < 1048576) (hn : 0 < numerator) (hd : 0 < denominator)
    (hden : denominator ≤ ((2 ^ limit : Nat) : Int))
    (hnum : numerator < ((2 ^ (limit + 1) : Nat) : Int)) :
    ∃ mid output : Int × R,
      iterateWhile leftCondition leftAdvance 1048576 (exponent, ratio numerator denominator) = some mid ∧
      iterateWhile rightCondition rightAdvance 1048576 mid = some output :=
  normalize_both (exponent, ratio numerator denominator) limit fits
    (ratio_lower numerator denominator limit hn hd hden)
    (ratio_upper numerator denominator limit hd hnum)

end IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.Forms.ScalarFP

variable {R : Type} [Sail.SailReal R] [Sail.SailReal.Laws R]

namespace BoundedRatio
open Sail.SailReal IsaWitness.Std.RealLaws

def integer (n : Int) (limit : Nat) (fits : n.natAbs < 2 ^ limit) :
    BoundedRatio limit (ofInt n : R) where
  numerator := n
  denominator := 1
  positive := by decide
  numerator_fits := fits
  denominator_fits := Nat.pow_pos (by decide)
  represents := by
    apply mul_cancel_left (pos_ne_zero (one_pos (R := R)))
    exact (ratio_cancel n 1 (by decide)).trans
      ((Laws.mul_comm one (ofInt n)).trans (Laws.mul_one _)).symm

def negate {limit : Nat} {x : R} (a : BoundedRatio limit x) : BoundedRatio limit (neg x) where
  numerator := -a.numerator
  denominator := a.denominator
  positive := a.positive
  numerator_fits := by simpa only [Int.natAbs_neg] using a.numerator_fits
  denominator_fits := a.denominator_fits
  represents := by rw [ratio_neg, a.represents]

theorem times_lt {a b p q : Nat} (ha : a < p) (hb : b ≤ q) (hq : 0 < q) :
    a * b < p * q :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (Nat.mul_lt_mul_of_pos_right ha hq)

def multiply {left right : Nat} {x y : R} (a : BoundedRatio left x) (b : BoundedRatio right y) :
    BoundedRatio (left + right) (mul x y) where
  numerator := a.numerator * b.numerator
  denominator := a.denominator * b.denominator
  positive := Nat.mul_pos a.positive b.positive
  numerator_fits := by
    rw [Int.natAbs_mul, Nat.pow_add]
    exact times_lt a.numerator_fits (Nat.le_of_lt b.numerator_fits) (Nat.pow_pos (by decide))
  denominator_fits := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul a.denominator_fits b.denominator_fits
  represents := by
    rw [Int.natCast_mul, ← ratio_mul _ _ _ _ (by have := a.positive; omega) (by have := b.positive; omega),
      a.represents, b.represents]

def sum {left right : Nat} {x y : R} (a : BoundedRatio left x) (b : BoundedRatio right y) :
    BoundedRatio (left + right + 1) (add x y) where
  numerator := a.numerator * b.denominator + b.numerator * a.denominator
  denominator := a.denominator * b.denominator
  positive := Nat.mul_pos a.positive b.positive
  numerator_fits := by
    have f1 := times_lt a.numerator_fits b.denominator_fits (Nat.pow_pos (by decide))
    have f2 := times_lt b.numerator_fits a.denominator_fits (Nat.pow_pos (by decide))
    rw [Nat.mul_comm (2 ^ right)] at f2
    have h :=
      Int.natAbs_add_le (a.numerator * b.denominator) (b.numerator * a.denominator)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [Nat.pow_succ, Nat.pow_add]
    omega
  denominator_fits := by
    have h := Nat.mul_le_mul a.denominator_fits b.denominator_fits
    rw [Nat.pow_succ, Nat.pow_add]
    omega
  represents := by
    rw [Int.natCast_mul, ← ratio_add _ _ _ _ (by have := a.positive; omega) (by have := b.positive; omega),
      a.represents, b.represents]

def reciprocal {limit : Nat} {x : R} (a : BoundedRatio limit x) (nonzero : x ≠ Sail.SailReal.zero) :
    BoundedRatio (limit + 1) (inv x) := by
  cases a with
  | mk n d hp hn hd he =>
    have dPositive : 0 < (d : Int) := by omega
    have nNonzero : n ≠ 0 := by
      intro h
      apply nonzero
      rw [h, ratio_zero] at he
      exact he.symm
    have dFits : d < 2 ^ (limit + 1) := Nat.lt_of_le_of_lt hd
      (Nat.pow_lt_pow_right (by decide) (by omega))
    cases n with
    | ofNat n =>
      have nNonzeroNat : n ≠ 0 := by
        intro same
        apply nNonzero
        rw [same]
        rfl
      have nPositive : 0 < (n : Int) := by
        have : 0 < n := Nat.pos_of_ne_zero nNonzeroNat
        omega
      refine ⟨(d : Int), n, by omega, dFits, ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_of_lt hn) (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (ratio_reciprocal n d nPositive dPositive).symm.trans (congrArg inv he)
    | negSucc n =>
      have nPositive : 0 < ((n + 1 : Nat) : Int) := by omega
      have alt : ratio (-((n + 1 : Nat) : Int)) d = x := he
      rw [ratio_neg] at alt
      have ratioNonzero := pos_ne_zero (ratio_pos (R := R) _ _ nPositive dPositive)
      refine ⟨-(d : Int), n + 1, by omega, by simpa using dFits, ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_of_lt hn) (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [ratio_neg, ← ratio_reciprocal _ _ nPositive dPositive, ← inv_neg ratioNonzero, alt]

def absolute {limit : Nat} {x : R} (a : BoundedRatio limit x) : BoundedRatio limit (abs x) := by
  unfold abs
  split
  · exact a.negate
  · exact a

theorem npow_two (n : Nat) : (npow (ofInt 2) n : R) = twoPower n := by
  rw [npow_eq_spec]
  induction n with
  | zero => rfl
  | succ n ih => rw [realNpowSpec, ih, twoPower_succ]

def binaryPower (n : Int) (limit : Nat) (fits : n.natAbs < limit) :
    BoundedRatio limit (zpow (ofInt 2) n : R) := by
  cases n with
  | ofNat n =>
    change n < limit at fits
    change BoundedRatio limit (npow (ofInt 2) n)
    rw [npow_two]
    exact integer ((2 ^ n : Nat) : Int) limit (Nat.pow_lt_pow_right (by decide) fits)
  | negSucc n =>
    change n + 1 < limit at fits
    change BoundedRatio limit (inv (npow (ofInt 2) (n + 1)))
    rw [npow_two]
    exact {
      numerator := 1
      denominator := 2 ^ (n + 1)
      positive := Nat.pow_pos (by decide)
      numerator_fits := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 0 < limit by omega)
      denominator_fits := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt fits)
      represents := (Laws.mul_comm one _).trans (Laws.mul_one _)
    }

def widen {source target : Nat} {x : R} (a : BoundedRatio source x) (h : source ≤ target) :
    BoundedRatio target x where
  numerator := a.numerator
  denominator := a.denominator
  positive := a.positive
  numerator_fits := Nat.lt_of_lt_of_le a.numerator_fits (Nat.pow_le_pow_right (by decide) h)
  denominator_fits := Nat.le_trans a.denominator_fits (Nat.pow_le_pow_right (by decide) h)
  represents := a.represents

theorem normalize {limit : Nat} {x : R} (a : BoundedRatio limit x) (positive : lt Sail.SailReal.zero x = true)
    (fits : limit < 1048576) (exponent : Int) :
    ∃ mid output : Int × R,
      iterateWhile leftCondition leftAdvance 1048576 (exponent, x) = some mid ∧
      iterateWhile rightCondition rightAdvance 1048576 mid = some output := by
  have denominator : 0 < (a.denominator : Int) := by have := a.positive; omega
  have numerator : 0 < a.numerator := by
    have scaled : mul (ofInt a.denominator : R) x = ofInt a.numerator :=
      (congrArg (mul (ofInt a.denominator)) a.represents.symm).trans
        (ratio_cancel _ _ denominator)
    have ordered := mul_lt_mul_left positive (ofInt_lt_of_lt (R := R) denominator)
    rw [mul_zero, scaled] at ordered
    by_cases h : 0 < a.numerator
    · exact h
    · have wrong := ofInt_le_of_le (R := R) (show a.numerator ≤ 0 by omega)
      have impossible := not_le_iff_lt.mpr ordered
      rw [wrong] at impossible
      cases impossible
  have numerator_fits : a.numerator < ((2 ^ (limit + 1) : Nat) : Int) := by
    have abs := a.numerator_fits
    have eq := Int.natAbs_of_nonneg (show 0 ≤ a.numerator by omega)
    have pow := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show limit < limit + 1 by omega)
    omega
  rw [← a.represents]
  exact normalize_ratio exponent _ _ limit fits numerator denominator (by have := a.denominator_fits; omega) numerator_fits

end BoundedRatio
end IsaWitness.Std.Forms.ScalarFP
