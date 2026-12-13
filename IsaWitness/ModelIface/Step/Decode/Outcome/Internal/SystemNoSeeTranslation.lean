/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeStageTwo
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
public import IsaWitness.ModelIface.Step.Shims

/-! SEE exclusion for stage-one walks and the complete address translator. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
#system_nonsee ArmFull.Functions.AArch64_S1Walk
#system_nonsee ArmFull.Functions.AArch64_S1Translate
#system_nonsee ArmFull.Functions.AArch64_TranslateAddress
end
