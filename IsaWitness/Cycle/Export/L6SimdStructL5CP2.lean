/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5C.QueryProjection
public import IsaWitness.Cycle.Proof.L6.L5C.BarrierProjection
public import IsaWitness.Cycle.Proof.L6.L5C.RaiseProjection
public import IsaWitness.Cycle.Proof.L6.L5C.BtiAlignErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5C.FormErrorProjection

/-!
# [X] L6 Lane L5C PR2 (`M3` A40) exports (D1126)

Exports `QueryProjection` (`ExecInvP`, `runOK2P_*`), `BarrierProjection`, `RaiseProjection`,
`BtiAlignErrorCalls`, and `FormErrorProjection`.
-/

namespace IsaWitness.Export.L6SimdStructL5CP2
open IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5C (
  ExecInvP projRegs_of_execInvP execInvP_same projRegs_of_same
  runOK2P_of_same runOK2P_of_untaken runOK2P_of_taken
  barrier_projection barrierExt_projection
  raise_undefined_runOK2P raise_see_runOK2P
  takenCall_projection btiCall_projection_of_entry
  spAlignmentFault_projection_of_entry alignmentAbort_projection_of_entry
  formError_runOK2P
)
end

end IsaWitness.Export.L6SimdStructL5CP2
