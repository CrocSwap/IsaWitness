/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpUnpackRaises
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpNaNRaises
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpUnpackRaises
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpSafeRaises
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
meta import Lean.Elab.Tactic
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

private theorem resultBumps_safe {α : Type} (sites : List Nat) (tail : Effects α)
    (safe : SafeRaises tail) :
    SafeRaises (ToFixed.resultBumps sites tail) := by
  induction sites with
  | nil => exact safe
  | cons site sites ih => exact ih

private theorem finishing_safe (size : Format) (outcome : BitVec size.bits × Bool)
    (inexact : Bool) (ctrl : BitVec 64) : SafeRaises (ToFixed.finishing size outcome inexact ctrl)
        :=
      by
  unfold ToFixed.finishing
  repeat' fp_value_safe_step

private theorem fromUnpacked_safe {real : Type} [SailReal real] [SailReal.Laws real] (size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (input : FPType × BitVec 1 × real)
    (ctrl : BitVec 64) : SafeRaises (ToFixed.fromUnpacked size fraction mode unsigned input ctrl) :=
      by
  unfold ToFixed.fromUnpacked
  iterate 110 (try first
      | apply resultBumps_safe
      | exact finishing_safe _ _ _ _
      | fp_value_safe_step)

theorem floatToInteger_safe {real : Type} [SailReal real] [SailReal.Laws real] (fmt size : Format)
    (fraction : Nat) (mode : ToFixed.Rounding) (unsigned : Bool) (source : BitVec fmt.bits)
    (ctrl : BitVec 64) : SafeRaises
        (ToFixed.floatToIntegerScaled (real := real) fmt size fraction mode unsigned source ctrl) :=
            by
  unfold ToFixed.floatToIntegerScaled
  iterate 120 (try first | apply resultBumps_safe | exact fromUnpacked_safe _ _ _ _ _ _ |
    exact unpackWithExceptions_safe _ _ _ _ | fp_value_safe_step)


end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
