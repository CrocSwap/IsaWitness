/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemInstrNoSee
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeEarly
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

#system_nonsee ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg7
#system_nonsee ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6
#system_nonsee ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5
end
