/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5A.StructureCollision
public import IsaWitness.Cycle.Proof.L6.L5A.StructureAbortPc
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEncodingsMult
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryMult
public import IsaWitness.Cycle.Proof.L6.L5A.LaneOrderAlgebra
public import IsaWitness.Cycle.Proof.L6.L5A.LaneSplitPrefix
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntrySimdStruct

/-!
# [X] L6 Lane L5A PR2 (`M3`) exports (D1048)

Exports `StructureCollision`, `StructureAbortPc`, `StructureEncodingsMult`,
`StructureEntryMult` (all 8 multiple-structure loads), `LaneOrderAlgebra`,
`LaneSplitPrefix`, and `StructureEntrySimdStruct` (`L6SimdStructFacts` instance).
-/

namespace IsaWitness.Export.L6SimdStructL5AP2
open IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5A (
  fin_pigeonhole bitVec_pigeonhole ec24_pair_collision
  laneSplitPrefix_of_btype laneSplitPrefixRegs
  laneTripleOutcome_of_ec24 laneTripleOutcome_of_structureEntry l6SimdStructFacts_inst
)
end

end IsaWitness.Export.L6SimdStructL5AP2
