/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.DataAbortProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.PacProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.SystemTrapProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.SvcCycleLift
public import IsaWitness.Cycle.Proof.User.Syndrome.EntryCycle357S
public import IsaWitness.Cycle.Proof.User.Syndrome.FpOnlyLanes
public import IsaWitness.Cycle.Proof.User.Syndrome.EntryNoDataV3Core

/-!
# [X] User Lane L5C PR3 (`M3` A40) exports (D1126)

Exports `DataAbortProjection`, `PacProjection`, `SystemTrapProjection`, `SvcCycleLift`,
`EntryCycle357S`, `FpOnlyLanes`, and `EntryNoDataV3Core`.
-/

namespace IsaWitness.Export.UserSimdStructL5CP3
open IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Syndrome (
  memRead_projection_of_frame memWrite_projection_of_frame
  memRead_ok_projRegs memWrite_ok_projRegs
  pacCall_projection_of_frame pacTrap_el2_projection pacEl3_projection
  sysAccessTrap_projection_of_entry atomicMonitor_projection_of_frame
  entryOffset_of_svc_pc4 entryOffset_of_exact
  entryHostPC_of_pc_plus4 entryHostPC_of_ne_svc entryHostPC_of_no_svc
  entryCycle357S_join entryEndRegs_trans retryTail_projRegs
  rangeTransferFrom_property rangeTransfer_property
  entryFetchOrExec_join
)
end

end IsaWitness.Export.UserSimdStructL5CP3
