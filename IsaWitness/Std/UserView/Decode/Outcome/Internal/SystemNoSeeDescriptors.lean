/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemNoSeeDriver
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemNoSeePhysical

/-! Exception tags for page-table descriptor operations and initial translation state. -/

open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
#system_nonsee ArmFull.Functions.AArch64_MemSwapTableDesc
#system_nonsee ArmFull.Functions.AArch64_S2InitialTTWState
#system_nonsee ArmFull.Functions.CreateAccDescDC
end
