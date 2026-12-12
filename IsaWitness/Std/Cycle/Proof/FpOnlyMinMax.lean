/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyArithmetic
public import IsaWitness.Std.Forms.ScalarFP.MinMaxValue
import all IsaWitness.Std.Forms.ScalarFP.MinMaxValue.Defs
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
public section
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
end IsaWitness.Std.Cycle.Proof
