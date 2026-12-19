/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.BarrierProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.RaiseProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.BtiAlignErrorCalls
public import IsaWitness.Cycle.Proof.User.Syndrome.FormErrorProjection

/-!
# [X] User Lane L5C PR2 (`M3` A40) exports (D1126)

Exports `QueryProjection` (`ExecInvP`, `runOK2P_*`), `BarrierProjection`, `RaiseProjection`,
`BtiAlignErrorCalls`, and `FormErrorProjection`.
-/

namespace IsaWitness.Export.UserSimdStructL5CP2
open IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Syndrome (
  ExecInvP projRegs_of_execInvP execInvP_same projRegs_of_same
  runOK2P_of_same runOK2P_of_untaken runOK2P_of_taken
  barrier_projection barrierExt_projection
  raise_undefined_runOK2P raise_see_runOK2P
  takenCall_projection btiCall_projection_of_entry
  spAlignmentFault_projection_of_entry alignmentAbort_projection_of_entry
  formError_runOK2P
)
end

end IsaWitness.Export.UserSimdStructL5CP2
