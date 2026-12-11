/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.RationalBounds
public import IsaWitness.Std.Forms.ScalarFP.RoundInput.Defs
import all IsaWitness.Std.Forms.ScalarFP.RoundInput.Defs

@[expose] public section

/-! Fuel-safe scalar rounding inputs established by the arithmetic paths. -/
open Sail Sail.SailReal ArmFull ArmFull.Functions
open IsaWitness.Std.RealLaws
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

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
        (fun a => pure (leftCondition a)) (exponent, SailReal.abs v) (fun a => pure (leftAdvance a)) =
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
  have modeled := iterateWhile_model (β := result) rightCondition rightAdvance 1048576 (input.left exponent)
  rw [input.right_eq] at modeled
  exact modeled

end RoundInput
end IsaWitness.Std.Forms.ScalarFP
