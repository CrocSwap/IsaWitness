/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5A.StructureTargets
public import IsaWitness.Cycle.Proof.L6.L5A.LaneAgree
public import IsaWitness.Cycle.Proof.L6.L5A.StructureOrderDefs
public import IsaWitness.Cycle.Proof.L6.L5A.StructureWriteBounds
public import IsaWitness.Cycle.Proof.L6.L5A.NoLaneChange24
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEncodings
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryCore
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryOne
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryLd2
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryThree
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryFour
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryCycle

/-!
# [X] L6 Lane L5A (`M3`) SimdStructureEntry core + Ld1/Ld2/Ld3/Ld4 exports (D1048)

Exports `StructureTargets`, `LaneAgree`, `LaneFault`, `StructureOrderDefs`,
`StructureWriteBounds`, `NoLaneChange24`, `StructureEntryCore`,
`StructureEntry{One,Ld2,Three,Four}`, and `StructureEntryCycle`.
-/

namespace IsaWitness.Export.L6SimdStructL5A
open IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5A (
  targetReg nextVectorReg rotateRegister laneTargets multipleTargets
  laneTargets_length laneTargets_take laneTargets_mem multipleTargets_mem
  LaneAgree LaneFault
  memoryLane memorySize multipleShape multipleFormat structureTargets
  formsStructureLoads StructureEntry
  multipleFormat_bound
  noLaneChange24
  schedule_Ld1Lane schedule_Ld1LanePost schedule_Ld1Replicate schedule_Ld1ReplicatePost
  schedule_Ld2Lane schedule_Ld2LanePost schedule_Ld2Replicate schedule_Ld2ReplicatePost
  schedule_Ld3Lane schedule_Ld3LanePost schedule_Ld3Replicate schedule_Ld3ReplicatePost
  schedule_Ld4Lane schedule_Ld4LanePost schedule_Ld4Replicate schedule_Ld4ReplicatePost
  cycle_ld1LanePost_ec24 cycle_ld2Lane_ec24 cycle_ld3Lane_ec24 cycle_ld4Lane_ec24
)
end

end IsaWitness.Export.L6SimdStructL5A
