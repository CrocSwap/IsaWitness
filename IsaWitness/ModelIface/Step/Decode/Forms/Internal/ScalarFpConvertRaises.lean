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

private theorem convertNaN_safe (src dst : Format) (x : BitVec src.bits) :
    SafeRaises (Precision.convertNaN src dst x) := True.intro

private theorem unpackCV_safe {real : Type} [SailReal real] (src : Format)
    (x : BitVec src.bits) (ctrl : BitVec 64) :
    SafeRaises (Precision.unpackCV (real := real) src x ctrl) := by
  unfold Precision.unpackCV
  repeat' first | exact unpackBase_safe _ _ _ _ | fp_value_safe_step

private theorem afterUnpack_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) (mode : Precision.Mode) :
    ∀ input, SafeRaises (Precision.afterUnpack (real := real) src dst op ctrl mode input) := by
  intro input
  unfold Precision.afterUnpack
  repeat' first | exact convertNaN_safe _ _ _ | fp_value_safe_step

theorem precisionConvert_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (src dst : Format) (op : BitVec src.bits) (ctrl : BitVec 64) :
    SafeRaises (Precision.convert (real := real) src dst op ctrl) := by
  unfold Precision.convert Precision.convertWithMode Precision.convertBody
  repeat' first
      | exact unpackCV_safe _ _ _
      | exact afterUnpack_safe _ _ _ _ _ _
      | fp_value_safe_step

theorem intToFloatAt_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (size : Convert.IntSize) (unsigned : Bool) (value : BitVec size.bits)
    (ctrl : BitVec 64) (fraction : Convert.Fraction size) :
    SafeRaises (Convert.integerToFloatAt (real := real) fmt size unsigned value ctrl fraction) := by
  unfold Convert.integerToFloatAt
  repeat' fp_value_safe_step


end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
