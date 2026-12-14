/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemReadNoSee02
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

#system_nonsee ArmFull.Functions.AArch64_AutoGen_SysRegRead
#system_nonsee_early ArmFull.Functions.AArch64_SysRegRead
#system_nonsee ArmFull.Functions.AArch64_SysRegRead
end

namespace IsaWitness.Std.UserView.Decode
public section
/-- Every raw system-register read excludes decoder retry for every selector and initial state. -/
theorem sysRegRead_noSee (op0 op1 crn crm op2 rt : Int) (s : State) :
    NoSee (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 rt s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 rt) s

end
end IsaWitness.Std.UserView.Decode
