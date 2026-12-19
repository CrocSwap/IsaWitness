/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureClearTop
public import IsaWitness.Cycle.Proof.User.Lanes.StructureAbortEC
public import IsaWitness.Cycle.Proof.User.Lanes.StructureExitCombinators

/-!
# [X] User Lane L5A PR5 (`M3`) Cycle exports (D1120)

Exports `StructureClearTop`, `StructureAbortEC`, and `StructureExitCombinators`.
-/

namespace IsaWitness.Export.UserSimdStructL5AP5
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Lanes (
  word_bit31_of_mask entryStructure_clearTop_of_dispatch
  structureAbortEC_of_read laneFault_ec24_of_read
  structureOtherExit_combine allStructureExit_combine
  mem_formsStructureLoads_ld1Lane mem_formsStructureLoads_ld1LanePost
  mem_formsStructureLoads_ld2Lane mem_formsStructureLoads_ld3Lane mem_formsStructureLoads_ld4Lane
  formsStructureLoads_length
)
end

end IsaWitness.Export.UserSimdStructL5AP5
