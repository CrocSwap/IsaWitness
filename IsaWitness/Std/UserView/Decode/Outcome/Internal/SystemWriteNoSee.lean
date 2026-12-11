/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemWriteNoSee01
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemNoSeePhysical
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemNoSeeEarly

public section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

#system_nonsee ArmFull.Functions.AArch64_AutoGen_SysRegWrite
#system_nonsee_early ArmFull.Functions.AArch64_SysRegWrite
#system_nonsee ArmFull.Functions.AArch64_SysRegWrite
end

namespace IsaWitness.Std.UserView.Decode
public section
/-- Every raw system-register write excludes decoder retry for every selector and initial state. -/
theorem sysRegWrite_noSee (op0 op1 crn crm op2 rt : Int) (s : State) :
    NoSee (_root_.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 rt s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 rt) s

end
end IsaWitness.Std.UserView.Decode
