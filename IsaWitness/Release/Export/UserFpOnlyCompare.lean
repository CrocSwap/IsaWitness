/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserFpOnlyArithmetic

/-! # User L2 (M9) FP effects without explicit raises. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
namespace IsaWitness.Release.Export.UserAccess
set_option autoImplicit false

section
variable {real : Type} [SailReal real]

theorem FpOnly.compareResult (fmt : Format) (a b : FPType × BitVec 1 × real)
    (signalAll : Bool) (fpcr : BitVec 64) :
    FpOnly (Compare.result fmt a b signalAll fpcr) := by
  unfold Compare.result
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.ite
    | apply FpOnly.bind
    | apply FpOnly.signal
    | apply FpOnly.processDenorms
    | apply FpOnly.pure

theorem FpOnly.compareValue (fmt : Format) (a b : BitVec fmt.bits)
    (signalAll : Bool) (fpcr : BitVec 64) :
    FpOnly (Compare.value (real := real) fmt a b signalAll fpcr) := by
  unfold Compare.value
  simp only [FpOnly]
  refine FpOnly.bind (FpOnly.unpack _ _ _) fun x =>
    FpOnly.bind (FpOnly.unpack _ _ _) fun y => ?_
  exact FpOnly.compareResult fmt x y signalAll fpcr
end

section
variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem FpOnly.minMaxBumps {α : Type} {sites : List Nat} {m : Effects α} (h : FpOnly m) :
    FpOnly (MinMax.bumpAll sites m) := by
  induction sites with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem FpOnly.minMaxFinish (fmt : Format) (minimum alternate : Bool)
    (a b : MinMax.Checked real) (fpcr : BitVec 64)
    (hn : ¬ IsNaN a.val.1 ∧ ¬ IsNaN b.val.1) :
    FpOnly (MinMax.finish fmt minimum alternate a b fpcr hn) := by
  unfold MinMax.finish
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.minMaxBumps
    | apply FpOnly.bind
    | apply FpOnly.ite
    | apply FpOnly.dite
    | apply FpOnly.pure
    | apply FpOnly.signal
    | apply FpOnly.refineResult
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.round
    | apply FpOnly.processDenorms

theorem FpOnly.minMaxAfter (fmt : Format) (minimum alternate : Bool)
    (a b : MinMax.Checked real) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (MinMax.afterUnpack fmt minimum alternate a b op1 op2 fpcr) := by
  unfold MinMax.afterUnpack
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.minMaxBumps
    | apply FpOnly.bind
    | apply FpOnly.ite
    | apply FpOnly.dite
    | apply FpOnly.pure
    | apply FpOnly.signal
    | apply FpOnly.refineResult
    | apply FpOnly.unpack
    | apply FpOnly.processNaNs
    | apply FpOnly.round
    | apply FpOnly.processDenorms
    | apply FpOnly.minMaxFinish

theorem FpOnly.minMaxBase (fmt : Format) (minimum alternate : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (MinMax.base (real := real) fmt minimum alternate op1 op2 fpcr) := by
  unfold MinMax.base
  refine FpOnly.minMaxBumps (FpOnly.bind (FpOnly.refineResult (FpOnly.unpack _ _ _)) fun a =>
    FpOnly.bind (FpOnly.refineResult (FpOnly.unpack _ _ _)) fun b => ?_)
  exact FpOnly.minMaxAfter _ _ _ _ _ _ _ _

theorem FpOnly.minMaxValue (fmt : Format) (minimum numeric : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (MinMax.value (real := real) fmt minimum numeric op1 op2 fpcr) := by
  unfold MinMax.value MinMax.alternateControl
  with_reducible repeat' first
    | (intro)
    | apply FpOnly.ite
    | apply FpOnly.minMaxBumps
    | apply FpOnly.bind
    | apply FpOnly.unpack
    | apply FpOnly.alt
    | apply FpOnly.pure
    | apply FpOnly.minMaxBase
end

end IsaWitness.Release.Export.UserAccess
