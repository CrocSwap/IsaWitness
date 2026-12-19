/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureSingleErrorOrder
public import IsaWitness.Cycle.Proof.User.Lanes.LaneSplitCore
public import IsaWitness.Cycle.Proof.User.Lanes.LaneSplitReadOrder

/-!
# [X] User Lane L5A PR6 (`M3`) Cycle exports (D1120)

Exports `StructureSingleErrorOrder`, `LaneSplitCore`, and `LaneSplitReadOrder`.
-/

namespace IsaWitness.Export.UserSimdStructL5AP6
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Lanes (
  errorOrder_fpTrap errorOrder_checkEL3 errorOrder_checkCptr errorOrder_checkFpen
  errorOrder_streamingTrap errorOrder_checkStreaming errorOrder_checkAdvSimd
  errorOrder_structureBaseProg errorOrder_loadStructureLane_of_writeV
  ld2Split_addr_step ld2Split_page_low ld2Split_page_high
  ld3Split_addr_step1 ld3Split_addr_step2 ld3Split_page_0 ld3Split_page_1 ld3Split_page_2
  not_entryOffsetFP_of_vlow_ne structureEntry_of_vlow_ne
  structureReadOrder_ld2_split structureReadOrder_three
)
end

end IsaWitness.Export.UserSimdStructL5AP6
