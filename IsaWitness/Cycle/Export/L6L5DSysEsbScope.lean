/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.SysEsbScope

/-!
# [X] L6 Lane L5D (`M3`) `SysEsbScope` export (D1138)

Exports `esbRunR_of_sys`, `esbRunR_of_userSys_ne`, `esbHint_runOK2_of_esbRunR`,
`userSys_runOK2_of_esbRunR`, `sysEsbScope_form_callArgs`, and
`userSys_runOK2_of_esbRunR_execInvP`.
-/

namespace IsaWitness.Cycle.Export.L6L5DSysEsbScope
open IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5D (
  esbRunR_of_sys esbRunR_of_userSys_ne esbHint_runOK2_of_esbRunR
  userSys_runOK2_of_esbRunR sysEsbScope_form_callArgs
  userSys_runOK2_of_esbRunR_execInvP
)
end

end IsaWitness.Cycle.Export.L6L5DSysEsbScope
