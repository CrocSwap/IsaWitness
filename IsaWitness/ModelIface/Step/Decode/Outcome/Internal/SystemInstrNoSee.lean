/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeEarly
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
#system_nonsee ArmFull.Functions.AArch64_SysInstr
end

namespace IsaWitness.Std.UserView.Decode
public section
/-- Every architectural exception from a raw system instruction excludes decoder retry. -/
theorem sysInstr_noSee (op0 op1 crn crm op2 rt : Int) (s : State) :
    NoSee (AArch64_SysInstr op0 op1 crn crm op2 rt s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_SysInstr op0 op1 crn crm op2 rt) s
end
end IsaWitness.Std.UserView.Decode
