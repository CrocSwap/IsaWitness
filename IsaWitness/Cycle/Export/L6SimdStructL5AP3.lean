/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5A.ErrorOrderKit
public import IsaWitness.Cycle.Proof.L6.L5A.StructureLaneFault
public import IsaWitness.Cycle.Proof.L6.L5A.StructureLaneOrder
public import IsaWitness.Cycle.Proof.L6.L5A.StructureReadOrder
public import IsaWitness.Cycle.Proof.L6.L5A.StructureOrderECDefs
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryWord
public import IsaWitness.Cycle.Proof.L6.L5A.StructureCycleLd1234

/-!
# [X] L6 Lane L5A PR3 (`M3`) exports (D1120)

Exports `ErrorOrderKit`, `StructureLaneFault`, `StructureLaneOrder`, `StructureReadOrder`,
`StructureOrderECDefs`, `StructureEntryWord`, and `StructureCycleLd1234`.
-/

namespace IsaWitness.Export.L6SimdStructL5AP3
open IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5A (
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

end IsaWitness.Export.L6SimdStructL5AP3
