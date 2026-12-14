/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5C.DataAbortProjection
public import IsaWitness.Cycle.Proof.L6.L5C.PacProjection
public import IsaWitness.Cycle.Proof.L6.L5C.SystemTrapProjection
public import IsaWitness.Cycle.Proof.L6.L5C.SvcCycleLift
public import IsaWitness.Cycle.Proof.L6.L5C.EntryCycle357S
public import IsaWitness.Cycle.Proof.L6.L5C.FpOnlyLanes
public import IsaWitness.Cycle.Proof.L6.L5C.EntryNoDataV3Core

/-!
# [X] L6 Lane L5C PR3 (`M3` A40) exports (D1126)

Exports `DataAbortProjection`, `PacProjection`, `SystemTrapProjection`, `SvcCycleLift`,
`EntryCycle357S`, `FpOnlyLanes`, and `EntryNoDataV3Core`.
-/

namespace IsaWitness.Export.L6SimdStructL5CP3
open IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5C (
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

end IsaWitness.Export.L6SimdStructL5CP3
