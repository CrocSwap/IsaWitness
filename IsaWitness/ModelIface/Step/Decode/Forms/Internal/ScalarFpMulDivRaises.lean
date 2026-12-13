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

theorem fpMul_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) :
    SafeRaises (fpMul (real := real) fmt op1 op2 ctrl) := by
  unfold fpMul fpMulPrefix fpMulBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | fp_value_safe_step

theorem fpDiv_safe {real : Type} [SailReal real] [SailReal.Laws real]
    (fmt : Format) (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) :
    SafeRaises (fpDiv (real := real) fmt op1 op2 ctrl) := by
  unfold fpDiv fpDivPrefix fpDivBody
  repeat' first
    | exact processNaNs_safe _ _ _ _ _ _ _
    | exact processNaNs3_safe _ _ _ _ _ _ _ _ _
    | exact processDenorms3_safe _ _ _ _ _
    | fp_value_safe_step

end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
