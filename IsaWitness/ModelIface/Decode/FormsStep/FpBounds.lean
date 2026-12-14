/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
public import IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws

/-!
# Scalar FP normalization, rational bounds, round input, and early-return (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpBounds
/-! ### Normalize/Defs -/
def iterateWhile {α : Type} (condition : α → Bool) (advance : α → α) : Nat → α → Option α
  | 0, _ => none
  | fuel + 1, value =>
    if condition value then iterateWhile condition advance fuel (advance value) else some value

def iterate {α : Type} (advance : α → α) : Nat → α → α
  | 0, value => value
  | n + 1, value => iterate advance n (advance value)

variable {real : Type} [SailReal real]

def leftCondition (value : Int × real) : Bool := lt_real value.2 1

def leftAdvance (value : Int × real) : Int × real := (value.1 - 1, mult_real value.2 2)

def rightCondition (value : Int × real) : Bool := gteq_real value.2 2

def rightAdvance (value : Int × real) : Int × real := (value.1 + 1, div_real value.2 2)

/-! ### Normalize -/
-- CORE: Preserve the Sail loop's fuel boundary for every abstract real carrier.

theorem iterateWhile_model {α β : Type} (condition : α → Bool) (advance : α → α)
    (fuel : Nat) (value : α) :
    ExceptT.run (sailWhileFuelM (m := SailME β) fuel (fun a => pure (condition a)) value
        (fun a => pure (advance a))) =
      (match iterateWhile condition advance fuel value with
       | none => throw (Sail.Error.FuelExhausted "loop")
       | some result => pure (.ok result)) := by
  induction fuel generalizing value with
  | zero => rfl
  | succ fuel ih =>
    change
      (if condition value then
        ExceptT.run (sailWhileFuelM (m := SailME β) fuel (fun a => pure (condition a))
          (advance value) (fun a => pure (advance a)))
      else pure (.ok value)) = _
    rw [iterateWhile]
    cases condition value <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (advance value)

/-- A state on the pure iteration trajectory witnesses completion before the fuel boundary. -/
theorem iterateWhile_terminates {α : Type} (condition : α → Bool) (advance : α → α)
    (fuel index : Nat) (value : α) (within : index < fuel)
    (stop : condition (iterate advance index value) = false) :
    ∃ result, iterateWhile condition advance fuel value = some result ∧ condition result = false :=
      by
  induction index generalizing fuel value with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      change condition value = false at stop
      exact ⟨value, by simp [iterateWhile, stop], stop⟩
  | succ index ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases checked : condition value
      · exact ⟨value, by simp [iterateWhile, checked], checked⟩
      · have nextStop : condition (iterate advance index (advance value)) = false := stop
        obtain ⟨result, ran, done⟩ := ih fuel (advance value) (by omega) nextStop
        exact ⟨result, by simp [iterateWhile, checked, ran], done⟩

variable {real : Type} [SailReal real]

/-! ### NormalizeBounds/Defs -/
variable {R : Type} [SailReal R] [Laws R]

def twoPower (n : Nat) : R := ofInt ((2 ^ n : Nat) : Int)

/-! ### NormalizeBounds -/
variable {R : Type} [SailReal R] [Laws R]

-- CORE: bound both normalization passes by a power of two and preserve the upper bound.

theorem twoPower_pos (n : Nat) : lt (SailReal.zero : R) (twoPower n) = true := by
  have positive : 0 < (2 ^ n : Nat) := Nat.pow_pos (by decide)
  exact ofInt_lt_of_lt (a := 0) (b := ((2 ^ n : Nat) : Int)) (by omega)

theorem twoPower_succ (n : Nat) : (twoPower (n + 1) : R) = mul (twoPower n) (ofInt 2) := by
  rw [twoPower, Nat.pow_succ, Int.natCast_mul, Laws.ofInt_mul]
  rfl

theorem twoPower_ge_two (n : Nat) : le (ofInt 2 : R) (twoPower (n + 1)) = true := by
  apply ofInt_le_of_le
  have positive : 0 < (2 ^ n : Nat) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

theorem iterate_left (n : Nat) (value : Int × R) :
    (iterate leftAdvance n value).2 = mul value.2 (twoPower n) := by
  induction n generalizing value with
  | zero => exact (Laws.mul_one _).symm
  | succ n ih =>
    rw [iterate, ih, twoPower_succ]
    change mul (mul value.2 (ofInt 2)) (twoPower n) =
      mul value.2 (mul (twoPower n) (ofInt 2))
    rw [Laws.mul_assoc, Laws.mul_comm (ofInt 2)]

theorem iterate_right (n : Nat) (value : Int × R) :
    (iterate rightAdvance n value).2 = mul value.2 (inv (twoPower n)) := by
  induction n generalizing value with
  | zero =>
    have invOne : inv (one : R) = one := calc
      _ = mul (inv one) one := (Laws.mul_one _).symm
      _ = mul one (inv one) := Laws.mul_comm _ _
      _ = _ := Laws.mul_inv _ (pos_ne_zero one_pos)
    change value.2 = mul value.2 (inv one)
    rw [invOne, Laws.mul_one]
  | succ n ih =>
    rw [iterate, ih, twoPower_succ, inv_mul (pos_ne_zero (twoPower_pos n))
      (pos_ne_zero (ofInt_lt_of_lt (R := R) (a := 0) (b := 2) (by decide))),
      Laws.mul_comm (inv (twoPower n)), ← Laws.mul_assoc]
    rfl

theorem left_stops (input : Int × R) (limit fuel : Nat) (fits : limit < fuel)
    (lower : le one (mul input.2 (twoPower limit)) = true) :
    ∃ result, iterateWhile leftCondition leftAdvance fuel input = some result ∧
      leftCondition result = false := by
  apply iterateWhile_terminates _ _ _ limit _ fits
  unfold leftCondition
  change lt (iterate leftAdvance limit input).2 one = false
  rw [iterate_left, Laws.lt_iff, lower]
  cases le (mul input.2 (twoPower limit)) one <;> rfl

theorem right_stops (input : Int × R) (limit fuel : Nat) (fits : limit < fuel)
    (upper : lt input.2 (twoPower (limit + 1)) = true) :
    ∃ result, iterateWhile rightCondition rightAdvance fuel input = some result ∧
      rightCondition result = false := by
  apply iterateWhile_terminates _ _ _ limit _ fits
  have positive := twoPower_pos (R := R) limit
  have order := mul_lt_mul_left upper (inv_pos positive)
  rw [twoPower_succ, ← Laws.mul_assoc, Laws.mul_comm (inv (twoPower limit)) (twoPower limit),
    Laws.mul_inv _ (pos_ne_zero positive), Laws.mul_comm one, Laws.mul_one,
    Laws.mul_comm (inv (twoPower limit))] at order
  change le (ofInt 2) (iterate rightAdvance limit input).2 = false
  rw [iterate_right]
  exact not_le_iff_lt.mpr order

theorem left_preserves_upper (limit fuel : Nat) (input output : Int × R)
    (upper : lt input.2 (twoPower (limit + 1)) = true)
    (result : iterateWhile leftCondition leftAdvance fuel input = some output) :
    lt output.2 (twoPower (limit + 1)) = true := by
  induction fuel generalizing input with
  | zero => cases result
  | succ fuel ih =>
    unfold iterateWhile at result
    cases h : leftCondition input
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at result
      simpa [result] using upper
    · simp only [h, ↓reduceIte] at result
      have two_pos : lt (SailReal.zero : R) (ofInt 2) = true := ofInt_lt_of_lt (a := 0) (b := 2)
        (by decide)
      have step := mul_lt_mul_left (show lt input.2 one = true from h) two_pos
      rw [Laws.mul_comm (ofInt 2) input.2, Laws.mul_one] at step
      have bounded := twoPower_ge_two (R := R) limit
      have next : lt (leftAdvance input).2 (twoPower (limit + 1)) = true := by
        rw [Laws.lt_iff, Bool.and_eq_true] at step ⊢
        refine ⟨Laws.le_trans _ _ _ step.1 bounded, ?_⟩
        cases h' : le (twoPower (limit + 1)) (leftAdvance input).2
        · rfl
        · have bad := Laws.le_trans _ _ _ bounded h'
          have failed : (!le (ofInt 2) (leftAdvance input).2) = true := step.2
          rw [bad] at failed
          exact failed
      exact ih (leftAdvance input) next result

theorem normalize_both (input : Int × R) (limit : Nat) (fits : limit < 1048576)
    (lower : le one (mul input.2 (twoPower limit)) = true)
    (upper : lt input.2 (twoPower (limit + 1)) = true) :
    ∃ mid output,
      iterateWhile leftCondition leftAdvance 1048576 input = some mid ∧
      iterateWhile rightCondition rightAdvance 1048576 mid = some output := by
  obtain ⟨mid, hmid, _⟩ := left_stops input limit 1048576 fits lower
  obtain ⟨output, hout, _⟩ := right_stops mid limit 1048576 fits
    (left_preserves_upper limit 1048576 input mid upper hmid)
  exact ⟨mid, output, hmid, hout⟩

/-! ### RationalBounds/Defs -/
variable {R : Type} [SailReal R] [Laws R]

def ratio (numerator denominator : Int) : R :=
  mul (ofInt numerator) (inv (ofInt denominator))





variable {R : Type} [Sail.SailReal R] [Sail.SailReal.Laws R]

/-- The numerator and positive denominator have a common size bound, indexed by their interpreted
  value. -/
structure BoundedRatio (limit : Nat) (value : R) where
  numerator : Int
  denominator : Nat
  positive : 0 < denominator
  numerator_fits : numerator.natAbs < 2 ^ limit
  denominator_fits : denominator ≤ 2 ^ limit
  represents : ratio numerator denominator = value

namespace BoundedRatio
open Sail.SailReal FpRealLaws

end BoundedRatio

/-! ### RationalBounds -/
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
      iterateWhile leftCondition leftAdvance 1048576 (exponent, ratio numerator denominator) = some
        mid ∧
      iterateWhile rightCondition rightAdvance 1048576 mid = some output :=
  normalize_both (exponent, ratio numerator denominator) limit fits
    (ratio_lower numerator denominator limit hn hd hden)
    (ratio_upper numerator denominator limit hd hnum)





variable {R : Type} [Sail.SailReal R] [Sail.SailReal.Laws R]

namespace BoundedRatio
open Sail.SailReal FpRealLaws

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
    rw [Int.natCast_mul, ← ratio_mul _ _ _ _ (by have := a.positive; omega)
      (by have := b.positive; omega),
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
    rw [Int.natCast_mul, ← ratio_add _ _ _ _ (by have := a.positive; omega)
      (by have := b.positive; omega),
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

theorem normalize {limit : Nat} {x : R} (a : BoundedRatio limit x) (positive : lt
  Sail.SailReal.zero x = true)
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
  exact normalize_ratio exponent _ _ limit fits numerator denominator
    (by have := a.denominator_fits; omega) numerator_fits

end BoundedRatio

/-! ### RoundInput/Defs -/
variable {R : Type} [SailReal R] [Laws R]

/-- The numerical input to FPRound after the caller's zero and special-value branches. -/
structure RoundInput (value : R) where
  nonzero : value ≠ SailReal.zero
  rational : Nonempty (BoundedRatio 8192 value)

namespace RoundInput

end RoundInput

/-! ### RoundInput -/
variable {R : Type} [SailReal R] [Laws R]

namespace RoundInput

theorem normalizes {value : R} (input : RoundInput value) (exponent : Int) :
    ∃ mid output : Int × R,
      iterateWhile leftCondition leftAdvance 1048576 (exponent, SailReal.abs value) = some mid ∧
      iterateWhile rightCondition rightAdvance 1048576 mid = some output := by
  rcases input.rational with ⟨representation⟩
  exact representation.absolute.normalize (abs_positive input.nonzero) (by decide) exponent

theorem left_isSome {value : R} (input : RoundInput value) (e : Int) :
    (iterateWhile leftCondition leftAdvance 1048576 (e, SailReal.abs value)).isSome := by
  obtain ⟨mid, _, h, _⟩ := input.normalizes e
  rw [h]
  rfl

def left {value : R} (input : RoundInput value) (e : Int) : Int × R :=
  (iterateWhile leftCondition leftAdvance 1048576 (e, SailReal.abs value)).get (input.left_isSome e)

theorem left_eq {value : R} (input : RoundInput value) (e : Int) :
    iterateWhile leftCondition leftAdvance 1048576 (e, SailReal.abs value) = some (input.left e) :=
  Option.eq_some_of_isSome (input.left_isSome e)

theorem right_isSome {value : R} (input : RoundInput value) (e : Int) :
    (iterateWhile rightCondition rightAdvance 1048576 (input.left e)).isSome := by
  obtain ⟨mid, output, first, second⟩ := input.normalizes e
  have midEq := Option.some.inj ((input.left_eq e).symm.trans first)
  rw [midEq, second]
  rfl

def right {value : R} (input : RoundInput value) (e : Int) : Int × R :=
  (iterateWhile rightCondition rightAdvance 1048576 (input.left e)).get (input.right_isSome e)

theorem right_eq {value : R} (input : RoundInput value) (e : Int) :
    iterateWhile rightCondition rightAdvance 1048576 (input.left e) = some (input.right e) :=
  Option.eq_some_of_isSome (input.right_isSome e)

theorem testNonzero {value : R} (input : RoundInput value) :
    bne value (0 : R) = true := by
  change (!beq value SailReal.zero) = true
  cases h : beq value SailReal.zero
  · rfl
  · exact False.elim (input.nonzero ((Laws.beq_iff value SailReal.zero).mp h))

theorem model_left {result value : Type} [SailReal value] [Laws value] {v : value}
    (input : RoundInput v) (exponent : Int) :
    sailWhileFuelM (m := SailME result) 1048576
        (fun a => pure (leftCondition a)) (exponent, SailReal.abs v) (fun a => pure (leftAdvance
          a)) =
      pure (input.left exponent) := by
  have modeled := iterateWhile_model (β := result) leftCondition leftAdvance 1048576
    (exponent, SailReal.abs v)
  rw [input.left_eq] at modeled
  exact modeled

theorem model_right {result value : Type} [SailReal value] [Laws value] {v : value}
    (input : RoundInput v) (exponent : Int) :
    sailWhileFuelM (m := SailME result) 1048576
        (fun a => pure (rightCondition a)) (input.left exponent) (fun a => pure (rightAdvance a)) =
      pure (input.right exponent) := by
  have modeled := iterateWhile_model (β := result) rightCondition rightAdvance 1048576 (input.left
    exponent)
  rw [input.right_eq] at modeled
  exact modeled

end RoundInput

/-! ### Early/Defs -/
abbrev Early (result value : Type) := ExceptT result Effects value

namespace Early
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

def exit {result value : Type} (v : result) : Early result value :=
  ExceptT.mk (pure (.error v))

def lift {result value : Type} (m : Effects value) : Early result value :=
  ExceptT.mk (Except.ok <$> m)

def close {result : Type} (m : Early result result) : Effects result := do
  match ← m.run with
  | .ok a => pure a
  | .error a => pure a

def widenResult {result value : Type} :
    Except result value → Except (Sail.Error exception ⊕ result) value
  | .ok a => .ok a
  | .error a => .error (.inr a)

def sail {result value : Type} (m : Early result value) : SailME result value :=
  ExceptT.mk (widenResult <$> m.run.sail)

end Early

/-! ### Early -/
namespace Early
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

private theorem sail_run
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] {result value : Type} (m : Early
      result value) (s : State) :
    ExceptT.run (sail m) s =
      (match m.run.sail s with
       | .ok v t => .ok (widenResult v) t
       | .error e t => .error e t) := by
  change (widenResult <$> m.run.sail) s = _
  cases h : m.run.sail s <;>
    simp only [Functor.map, EStateM.map, h]

theorem sail_pure {result value : Type} (v : value) :
    sail (pure v : Early result value) = pure v := rfl

theorem sail_exit {result value : Type} (v : result) :
    sail (exit v : Early result value) = SailME.throw v := rfl

theorem sail_lift
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] {result value : Type} (m : Effects
      value) :
    sail (lift m : Early result value) = liftM m.sail := by
  show (ExceptT.mk _ : SailME result value) = ExceptT.mk _
  change (widenResult <$> (Except.ok <$> m).sail) =
    EStateM.bind m.sail (fun a => pure (.ok a))
  rw [Effects.sail_map_effect]
  funext s
  cases h : m.sail s <;>
    simp only [Functor.map, EStateM.map, EStateM.bind, h, widenResult] <;> rfl

private theorem bind_run {result a b : Type} (m : Early result a) (k : a → Early result b) (s :
  State) :
    ((m >>= k).run).sail s =
      match m.run.sail s with
      | .error e t => .error e t
      | .ok (.error e) t => .ok (.error e) t
      | .ok (.ok a) t => (k a).run.sail t := by
  change (Effects.sail (m.run >>= fun x => match x with
    | .ok a => (k a).run
    | .error e => pure (.error e))) s = _
  rw [Effects.sail_bind_effect]
  cases h : m.run.sail s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok v t => cases v <;> simp only [Bind.bind, EStateM.bind, h] <;> rfl

theorem sail_bind
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] {result a b : Type} (m : Early
      result a) (k : a → Early result b) :
    sail (m >>= k) = (sail m >>= fun v => sail (k v)) := by
  show (ExceptT.mk _ : SailME result b) = ExceptT.mk _
  change ExceptT.run (sail (m >>= k)) = ExceptT.run (sail m >>= fun v => sail (k v))
  funext s
  rw [sail_run, bind_run]
  change _ = EStateM.bind (ExceptT.run (sail m)) (ExceptT.bindCont (fun v => sail (k v))) s
  simp only [EStateM.bind, sail_run]
  cases h : m.run.sail s with
  | error e t => rfl
  | ok v t =>
    cases v with
    | error a => rfl
    | ok a => exact (sail_run (k a) t).symm

theorem sail_if
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] {result value : Type} (p : Prop)
      [Decidable p]
    (yes no : Early result value) :
    sail (if p then yes else no) = if p then sail yes else sail no := by
  split <;> rfl

theorem sail_map
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] {result a b : Type} (f : a → b) (m :
      Early result a) :
    sail (f <$> m) = (f <$> sail m) := by
  rw [show f <$> m = (m >>= fun v => pure (f v)) from rfl, sail_bind]
  simp only [sail_pure]
  rfl

theorem sail_close {result : Type} (m : Early result result) :
    (close m).sail = SailME.run (sail m) := by
  unfold close SailME.run PreSail.PreSailME.run
  rw [Effects.sail_bind_effect]
  funext s
  simp only [Bind.bind, EStateM.bind, sail_run]
  cases h : m.run.sail s with
  | error e t => rfl
  | ok v t => cases v <;> rfl

end Early
end IsaWitness.ModelIface.Decode.FormsStep.FpBounds
