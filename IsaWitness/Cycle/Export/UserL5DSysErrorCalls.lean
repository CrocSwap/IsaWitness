/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Structure.SysErrorCalls

/-!
# [X] User Lane L5D (`M3`) `SysErrorCalls` export (D1138)

Exports `SysCallArgQ`, `sys_call_runOK2`, `userSys_call_runOK2`, `sysErrorCalls`,
and `sysErrorCalls_execInvP` for `Call.sys` / `Call.userSys` via `PartTakenTerm`.
-/

namespace IsaWitness.Cycle.Export.UserL5DSysErrorCalls
open IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Structure (
  SysCallArgQ sys_call_runOK2 userSys_call_runOK2 sysErrorCalls sysErrorCalls_execInvP
)
end

end IsaWitness.Cycle.Export.UserL5DSysErrorCalls
