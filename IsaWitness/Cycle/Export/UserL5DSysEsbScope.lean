/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Structure.SysEsbScope

/-!
# [X] User Lane L5D (`M3`) `SysEsbScope` export (D1138)

Exports `esbRunR_of_sys`, `esbRunR_of_userSys_ne`, `esbHint_runOK2_of_esbRunR`,
`userSys_runOK2_of_esbRunR`, `sysEsbScope_form_callArgs`, and
`userSys_runOK2_of_esbRunR_execInvP`.
-/

namespace IsaWitness.Cycle.Export.UserL5DSysEsbScope
open IsaWitness.Cycle.Proof.User.Structure
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Structure (
  esbRunR_of_sys esbRunR_of_userSys_ne esbHint_runOK2_of_esbRunR
  userSys_runOK2_of_esbRunR sysEsbScope_form_callArgs
  userSys_runOK2_of_esbRunR_execInvP
)
end

end IsaWitness.Cycle.Export.UserL5DSysEsbScope
