/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpNaNRaises
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpSafeRaises
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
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

theorem fpAdd_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (fpAdd (real := real) fmt op1 op2 ctrl fpexc) := by
  unfold fpAdd fpAddPrefix fpAddBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | fp_value_safe_step

theorem fpSub_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (fpSub (real := real) fmt op1 op2 ctrl fpexc) := by
  unfold fpSub fpSubPrefix fpSubBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | fp_value_safe_step

end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
