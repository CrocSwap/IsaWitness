/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.RoundInput

@[expose] public section

/-! Finite intermediate values sent to FPRound by scalar arithmetic. -/
open Sail Sail.SailReal ArmFull ArmFull.Functions
open IsaWitness.Std.RealLaws

set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP.RoundInput

variable {R : Type} [SailReal R] [Laws R]

private theorem checkedNonzero {x : R} (h : eq_real x 0 = false) : x ≠ (SailReal.zero : R) := by
  intro same
  have equal := (Laws.beq_iff x SailReal.zero).2 same
  change eq_real x 0 = true at equal
  rw [equal] at h
  cases h

private theorem productNonzero {x y : R} (left : x ≠ (SailReal.zero : R))
    (right : y ≠ (SailReal.zero : R)) : mul x y ≠ (SailReal.zero : R) := by
  intro h
  exact right (mul_cancel_left left (h.trans (mul_zero x).symm))

private theorem inverseNonzero {x : R} (h : x ≠ (SailReal.zero : R)) :
    inv x ≠ (SailReal.zero : R) := by
  intro eq
  have one := Laws.mul_inv x h
  rw [eq, mul_zero] at one
  exact Laws.zero_ne_one one

-- CORE: each arithmetic result is a bounded signed rational and rounding is reached only on nonzero paths.
theorem add {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (nonzero : eq_real (add_real x y) 0 = false) : RoundInput (add_real x y) :=
  ⟨checkedNonzero nonzero, by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.sum right).widen (by decide)⟩⟩

theorem sub {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (nonzero : eq_real (sub_real x y) 0 = false) : RoundInput (sub_real x y) :=
  ⟨checkedNonzero nonzero, by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.sum right.negate).widen (by decide)⟩⟩

theorem mul {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (lx : x ≠ (SailReal.zero : R)) (ly : y ≠ (SailReal.zero : R)) : RoundInput (mult_real x y) :=
  ⟨productNonzero lx ly, by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.multiply right).widen (by decide)⟩⟩

theorem div {x y : R} (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (lx : x ≠ (SailReal.zero : R)) (ly : y ≠ (SailReal.zero : R)) : RoundInput (div_real x y) :=
  ⟨productNonzero lx (inverseNonzero ly), by
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(left.multiply (right.reciprocal ly)).widen (by decide)⟩⟩

theorem mulAdd {a x y : R} (ha : Nonempty (BoundedRatio 1280 a))
    (hx : Nonempty (BoundedRatio 1280 x)) (hy : Nonempty (BoundedRatio 1280 y))
    (nonzero : eq_real (add_real a (mult_real x y)) 0 = false) :
    RoundInput (add_real a (mult_real x y)) :=
  ⟨checkedNonzero nonzero, by
    obtain ⟨addend⟩ := ha
    obtain ⟨left⟩ := hx
    obtain ⟨right⟩ := hy
    exact ⟨(addend.sum (left.multiply right)).widen (by decide)⟩⟩

end IsaWitness.Std.Forms.ScalarFP.RoundInput
