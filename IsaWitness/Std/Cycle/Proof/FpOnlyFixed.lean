/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FpOnlyUnpack
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
public import IsaWitness.Std.Forms.ScalarFP.FixedPointValue
public import IsaWitness.Std.Forms.ScalarFP.ToIntValue
import all IsaWitness.Std.Forms.ScalarFP.FixedPointValue.Defs
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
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
    FpOnly (ToFixed.floatToIntegerScaled (real := real) fmt size fraction mode unsigned op fpcr) := by
  unfold ToFixed.floatToIntegerScaled
  refine FpOnly.resultBumps (FpOnly.bind FpOnly.alt fun alternative => ?_)
  exact FpOnly.bind (FpOnly.unpackWithExceptions _ _ _ _) fun input =>
    FpOnly.fromUnpacked size fraction mode unsigned input fpcr

theorem FpOnly.floatToInteger (fmt size : Format) (mode : ToFixed.Rounding)
    (unsigned : Bool) (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    FpOnly (ToFixed.floatToInteger (real := real) fmt size mode unsigned op fpcr) :=
  FpOnly.floatToIntegerScaled (real := real) fmt size 0 mode unsigned op fpcr

theorem FpOnly.convertAt (fmt : Format) (size : Convert.IntSize) (unsigned : Bool)
    (op : BitVec fmt.bits) (fpcr : BitVec 64) (mode : ToFixed.Rounding) (fraction : Nat) :
    FpOnly (Forms.ScalarFP.ToInt.convertAt (real := real) fmt size unsigned op fpcr mode fraction) := by
  cases size <;> rw [Forms.ScalarFP.ToInt.convertAt] <;> apply FpOnly.floatToIntegerScaled

theorem FpStop.toIntTransfer (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fpcr : BitVec 64) (mode : ToFixed.Rounding) (first last fraction : Nat) :
    FpStop (Forms.ScalarFP.ToInt.transfer (real := real) fmt size d n unsigned fpcr mode first last fraction) := by
  unfold Forms.ScalarFP.ToInt.transfer
  exact FpStop.control.bumps _ (FpStop.peek fun source => FpOnly.lower
    (FpOnly.convertAt (real := real) fmt size unsigned source fpcr mode fraction) (FpStop.toInt size d))

end
end IsaWitness.Std.Cycle.Proof
