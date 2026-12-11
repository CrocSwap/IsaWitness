/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Normalize
public import IsaWitness.Std.Kit.RealLaws
public import IsaWitness.Std.Forms.ScalarFP.NormalizeBounds.Defs
import all IsaWitness.Std.Forms.ScalarFP.NormalizeBounds.Defs

@[expose] public section

/-! Fuel bounds from the input mantissa bounds for the frozen rounding normalization. -/
open Sail Sail.SailReal
open ArmFull ArmFull.Functions
open IsaWitness.Std.RealLaws
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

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
      have two_pos : lt (SailReal.zero : R) (ofInt 2) = true := ofInt_lt_of_lt (a := 0) (b := 2) (by decide)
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

end IsaWitness.Std.Forms.ScalarFP
