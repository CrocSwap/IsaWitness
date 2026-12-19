/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyPrecision

/-! # User L2 (M9) FP-only fixed, integer and JavaScript conversions. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

section
variable {real : Type} [SailReal real]

theorem FpOnly.resultBumps {α : Type} {sites : List Nat} {m : Effects α} (h : FpOnly m) :
    FpOnly (ToFixed.resultBumps sites m) := by
  induction sites with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem FpOnly.finishing (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (fpcr : BitVec 64) :
    FpOnly (ToFixed.finishing size outcome inexact fpcr) := by
  unfold ToFixed.finishing
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.ite
    | apply FpOnly.bind
    | apply FpOnly.signal
    | apply FpOnly.pure

theorem FpOnly.fromUnpacked (size : Format) (fraction : Nat) (mode : ToFixed.Rounding)
    (unsigned : Bool) (input : FPType × BitVec 1 × real) (fpcr : BitVec 64) :
    FpOnly (ToFixed.fromUnpacked size fraction mode unsigned input fpcr) := by
  unfold ToFixed.fromUnpacked
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.ite
    | apply FpOnly.bind
    | apply FpOnly.signal
    | apply FpOnly.pure
  all_goals exact FpOnly.resultBumps (FpOnly.finishing _ _ _ _)

theorem FpOnly.floatToIntegerScaled (fmt size : Format) (fraction : Nat)
    (mode : ToFixed.Rounding) (unsigned : Bool) (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (ToFixed.floatToIntegerScaled (real := real) fmt size fraction mode
      unsigned op fpcr) := by
  unfold ToFixed.floatToIntegerScaled
  refine FpOnly.resultBumps (FpOnly.bind FpOnly.alt fun alternative => ?_)
  exact FpOnly.bind (FpOnly.unpackWithExceptions _ _ _ _) fun input =>
    FpOnly.fromUnpacked size fraction mode unsigned input fpcr

theorem FpOnly.convertAt (fmt : Format) (size : Convert.IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : ToFixed.Rounding) (fraction : Nat) :
    FpOnly (Forms.ScalarFP.ToInt.convertAt (real := real) fmt size unsigned op fpcr mode
      fraction) := by
  cases size <;> rw [Forms.ScalarFP.ToInt.convertAt] <;> apply FpOnly.floatToIntegerScaled

end

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem FpOnly.integerToFloatAt (fmt : Format) (size : Convert.IntSize) (unsigned : Bool)
    (x : BitVec size.bits) (fpcr : BitVec 64) (fraction : Convert.Fraction size) :
    FpOnly (Convert.integerToFloatAt (real := real) fmt size unsigned x fpcr fraction) := by
  unfold Convert.integerToFloatAt
  simp only [FpOnly]
  apply FpOnly.dite
  · intro; trivial
  · intro; apply FpOnly.round

end

section
variable {real : Type} [SailReal real]

theorem FpOnly.javascriptComplete (op fpcr : BitVec 64)
    (x : JavaScriptToInt.Unpacked (real := real)) :
    FpOnly (JavaScriptToInt.complete op fpcr x) := by
  unfold JavaScriptToInt.complete
  dsimp only
  repeat' first | apply FpOnly.ite | (rw [FpOnly]) | trivial

theorem FpOnly.javascript (op fpcr : BitVec 64) :
    FpOnly (JavaScriptToInt.computation (real := real) op fpcr) := by
  unfold JavaScriptToInt.computation
  simp only [FpOnly]
  refine FpOnly.bind FpOnly.alt fun alternative => ?_
  exact FpOnly.bind (FpOnly.unpackWithExceptions _ _ _ _) fun x =>
    FpOnly.javascriptComplete op fpcr x

end

end IsaWitness.Release.Export.UserAccess
