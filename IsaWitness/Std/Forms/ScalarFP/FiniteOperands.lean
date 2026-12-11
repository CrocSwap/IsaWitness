/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.RationalBounds

@[expose] public section

/-! Integer-ratio certificates for the finite operand expressions in FPUnpack. -/
open Sail Sail.SailReal ArmFull ArmFull.Functions IsaWitness.Std.RealLaws
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

variable {R : Type} [SailReal R] [Laws R]

-- CORE: bound the integer fraction and binary exponent separately before combining them.
def fractionRatio {width : Nat} (fraction : BitVec width) (fits : width ≤ 52) :
    BoundedRatio 106 (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int)))) :=
  let significand :=
    BoundedRatio.integer (fraction.toNat : Int) 53
      (Nat.lt_of_lt_of_le fraction.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  let scale := BoundedRatio.binaryPower (R := R) (-(width : Int)) 53 (by
    rw [Int.natAbs_neg, Int.natAbs_natCast]; omega)
  significand.multiply scale

def finiteNormal {width : Nat} (fraction : BitVec width) (fits : width ≤ 52)
    (exponent : Int) (expFits : exponent.natAbs < 1100) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) exponent)
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int)))))) :=
  let implicitOne := BoundedRatio.integer (R := R) 1 1 (by decide)
  let sig := implicitOne.sum (fractionRatio (R := R) fraction fits)
  let scale := BoundedRatio.binaryPower (R := R) exponent 1100 expFits
  (scale.multiply sig).widen (by decide)

def finiteDenormal {width : Nat} (fraction : BitVec width) (fits : width ≤ 52)
    (exponent : Int) (expFits : exponent.natAbs < 1100) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) exponent)
        (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int))))) :=
  let sig := fractionRatio (R := R) fraction fits
  let scale := BoundedRatio.binaryPower (R := R) exponent 1100 expFits
  (scale.multiply sig).widen (by decide)

theorem exponent_fits {width : Nat} (exponent : BitVec width)
    (bias : Nat) (biasFits : bias ≤ 1023)
    (maxExponent : exponent.toNat ≤ bias + 1024) :
    (((exponent.toNat : Int) - (bias : Int)).natAbs) < 1100 := by
  have lower : -1100 < (exponent.toNat : Int) - (bias : Int) := by omega
  have upper : (exponent.toNat : Int) - (bias : Int) < 1100 := by omega
  omega

def finiteHalf (exponent : BitVec 5) (fraction : BitVec 10) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) ((exponent.toNat : Int) - 15))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-10))))) := by
  apply finiteNormal fraction (by decide) _ (exponent_fits exponent 15 (by decide) (by
    have := exponent.isLt
    omega))

def finiteSingle (exponent : BitVec 8) (fraction : BitVec 23) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) ((exponent.toNat : Int) - 127))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-23))))) := by
  apply finiteNormal fraction (by decide) _ (exponent_fits exponent 127 (by decide) (by
    have := exponent.isLt
    omega))

def finiteDouble (exponent : BitVec 11) (fraction : BitVec 52) :
    BoundedRatio 1280
      (mult_real (real_power (2 : R) ((exponent.toNat : Int) - 1023))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-52))))) := by
  apply finiteNormal fraction (by decide) _ (exponent_fits exponent 1023 (by decide) (by
    have := exponent.isLt
    omega))

-- CORE: the decoded fraction is nonzero on the denormal path, and each scale is positive.
private theorem twoPower_positive (exponent : Int) : lt SailReal.zero (real_power (2 : R) exponent) = true := by
  have pos : lt (SailReal.zero : R) (ofInt 2) = true := ofInt_lt_of_lt (by decide)
  have natPos (n : Nat) : lt (SailReal.zero : R) (npow (ofInt 2) n) = true := by
    rw [npow_eq_spec]
    induction n with
    | zero => exact one_pos
    | succ n ih => exact mul_pos ih pos
  cases exponent with
  | ofNat n => exact natPos n
  | negSucc n => exact inv_pos (natPos (n + 1))

theorem finiteDenormal_nonzero {width : Nat} (fraction : BitVec width) (exponent : Int)
    (nonzero : IsZero fraction ≠ true) :
    (mult_real (real_power (2 : R) exponent)
      (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int))))) ≠
      (SailReal.zero : R) := by
  have nonzeroNat : fraction.toNat ≠ 0 := by
    intro same
    have eq : fraction = 0 := BitVec.eq_of_toNat_eq (by simpa using same)
    subst fraction
    apply nonzero
    simp [IsZero, Sail.BitVec.length]
  have fractionPos : lt (SailReal.zero : R) (to_real fraction.toNat) = true :=
    ofInt_lt_of_lt (by omega)
  exact pos_ne_zero (mul_pos (twoPower_positive exponent)
    (mul_pos fractionPos (twoPower_positive (-(width : Int)))))

theorem finiteNormal_nonzero {width : Nat} (fraction : BitVec width) (exponent : Int) :
    (mult_real (real_power (2 : R) exponent)
      (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int)))))) ≠
      (SailReal.zero : R) := by
  let term : R := mult_real (to_real fraction.toNat) (real_power (2 : R) (-(width : Int)))
  have nonnegative : le SailReal.zero term = true :=
    Laws.mul_nonneg _ _ (ofNat_nonneg _) (le_of_lt (twoPower_positive _))
  have atLeastOne := Laws.add_le_add_left SailReal.zero term one nonnegative
  rw [Laws.add_zero] at atLeastOne
  have significand : lt SailReal.zero (add one term) = true := by
    apply not_le_iff_lt.mp
    cases reverse : le (add one term) SailReal.zero
    · rfl
    · have contrary := Laws.le_trans _ _ _ atLeastOne reverse
      rw [one_not_le_zero] at contrary
      cases contrary
  exact pos_ne_zero (mul_pos (twoPower_positive exponent) significand)

end IsaWitness.Std.Forms.ScalarFP
