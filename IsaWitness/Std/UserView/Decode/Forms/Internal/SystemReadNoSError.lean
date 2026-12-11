/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemReadNoSError02
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SystemNoSErrorDriver

public section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView
namespace IsaWitness.Std.UserView.Decode
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false

#system_nonserror ArmFull.Functions.AArch64_AutoGen_SysRegRead
#system_nonserror ArmFull.Functions.AArch64_SysRegRead early
#system_nonserror ArmFull.Functions.AArch64_SysRegRead

/-- The raw MRS payload avoids SError for every selector and incoming state. -/
theorem sysRegRead_noSError (op0 op1 crn crm op2 rt : Int) (s : State) :
    AvoidsSErrorAt (AArch64_SysRegRead op0 op1 crn crm op2 rt) s := by
  intro iesb t raised
  exact Bool.noConfusion
    (SystemNoSError.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 rt s _ t raised)

end IsaWitness.Std.UserView.Decode
end
