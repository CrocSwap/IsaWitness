/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5D.ReadPairErrorCalls

/-!
# [X] L6 Lane L5D (`M3`) `ReadPairErrorCalls` export (D1138)

Exports `readP_runOK2`, `readP_runOK2_callTaken`, `readPairErrorCalls`,
`readPairErrorCalls_execInvP`, and `readPair_continuation_runOK2`.
-/

namespace IsaWitness.Cycle.Export.L6L5DReadPairErrorCalls
open IsaWitness.Cycle.Proof.L6.L5D
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5D (
  readP_runOK2 readP_runOK2_callTaken readPairErrorCalls
  readPairErrorCalls_execInvP readPair_continuation_runOK2
)
end

end IsaWitness.Cycle.Export.L6L5DReadPairErrorCalls
