/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.SysErrorCalls

/-!
# [X] L6 Lane L5D (`M3`) `SysErrorCalls` export (D1138)

Exports `SysCallArgQ`, `sys_call_runOK2`, `userSys_call_runOK2`, `sysErrorCalls`,
and `sysErrorCalls_execInvP` for `Call.sys` / `Call.userSys` via `PartTakenTerm`.
-/

namespace IsaWitness.Cycle.Export.L6L5DSysErrorCalls
open IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5D (
  SysCallArgQ sys_call_runOK2 userSys_call_runOK2 sysErrorCalls sysErrorCalls_execInvP
)
end

end IsaWitness.Cycle.Export.L6L5DSysErrorCalls
