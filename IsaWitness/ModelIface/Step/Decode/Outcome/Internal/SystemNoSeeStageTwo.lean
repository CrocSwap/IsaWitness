/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeDescriptors
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
public import IsaWitness.ModelIface.Step.Shims

/-! SEE exclusion for exception entry and stage-two address translation. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
#system_nonsee ArmFull.Functions.AArch64_TakeException
#system_nonsee ArmFull.Functions.AArch64_S2Walk
#system_nonsee ArmFull.Functions.AArch64_S2Translate
end
