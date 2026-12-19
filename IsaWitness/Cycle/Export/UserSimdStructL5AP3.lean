/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.ErrorOrderKit
public import IsaWitness.Cycle.Proof.User.Lanes.StructureLaneFault
public import IsaWitness.Cycle.Proof.User.Lanes.StructureLaneOrder
public import IsaWitness.Cycle.Proof.User.Lanes.StructureReadOrder
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderECDefs
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryWord
public import IsaWitness.Cycle.Proof.User.Lanes.StructureCycleLd1234

/-!
# [X] User Lane L5A PR3 (`M3`) exports (D1120)

Exports `ErrorOrderKit`, `StructureLaneFault`, `StructureLaneOrder`, `StructureReadOrder`,
`StructureOrderECDefs`, `StructureEntryWord`, and `StructureCycleLd1234`.
-/

namespace IsaWitness.Export.UserSimdStructL5AP3
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Lanes (
  errorOrder_done errorOrder_bumps errorOrder_range errorOrder_of_calls_raises
  structureExitProg_quiet errorOrder_structureExitProg errorOrder_storeStructureLane
  errorOrder_accASIMDProg errorOrder_baseProg errorOrder_storeLoop
  LaneFault.prepend LaneAgree.of_updateZ thenProg_run loadStructureLane_error_cases
  structureReadOrder_two
  StructureExitEC StructureEntry.toExitEC
  StructureEntry.nonEmpty clearTop_ld1LanePost clearTop_ld2Lane clearTop_ld3Lane clearTop_ld4Lane
  entryStructure_ld1LanePost entryStructure_ld2Lane entryStructure_ld3Lane entryStructure_ld4Lane
)
end

end IsaWitness.Export.UserSimdStructL5AP3
