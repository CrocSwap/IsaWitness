/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureFaultForm
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2LanePost
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Replicate
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2ReplicatePost
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld3Lane
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld3LanePost
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld3Replicate
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld3ReplicatePost
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld4Lane
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld4LanePost
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld4Replicate
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld4ReplicatePost
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem StructureOrder.singleLoad (n : Nat) (f : SingleStructureFormat true) (rn : BitVec 5)
    (post : Option (BitVec 5)) (rt : Fin 32) :
    StructureOrder (laneTargets n rt) (singleStructureNProg n true f rn post rt) := by
  unfold singleStructureNProg
  exact structureBase _ _ _ fun _ _ => loop (LaneRun.singleTransfers _ _ _ _ _ _ _)

private theorem censusLd2Lane : StructureFaultForm Ld2Lane.witness := by
  refine StructureOrder.cases Ld2Lane.exec Ld2Lane.encode Ld2Lane.form.seeIndex [7, 4342] ?_
  intro v
  change StructureOrder (structureTargets (Ld2Lane.encode v)) (Ld2Lane.program v)
  have eq : structureTargets (Ld2Lane.encode v) = laneTargets 2 (target v.rt) := by
    unfold structureTargets
    rw [Ld2Lane.field_rt]
    simp only [Ld2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld2Lane.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd2LanePost : StructureFaultForm Ld2LanePost.witness := by
  refine StructureOrder.cases Ld2LanePost.exec Ld2LanePost.encode Ld2LanePost.form.seeIndex [4343] ?_
  intro v
  change StructureOrder (structureTargets (Ld2LanePost.encode v)) (Ld2LanePost.program v)
  have eq : structureTargets (Ld2LanePost.encode v) = laneTargets 2 (target v.rt) := by
    unfold structureTargets
    rw [Ld2LanePost.field_rt]
    simp only [Ld2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld2LanePost.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd2Replicate : StructureFaultForm Ld2Replicate.witness := by
  refine StructureOrder.cases Ld2Replicate.exec Ld2Replicate.encode Ld2Replicate.form.seeIndex [7, 4344] ?_
  intro v
  change StructureOrder (structureTargets (Ld2Replicate.encode v)) (Ld2Replicate.program v)
  have eq : structureTargets (Ld2Replicate.encode v) = laneTargets 2 (target v.rt) := by
    unfold structureTargets
    rw [Ld2Replicate.field_rt]
    simp only [Ld2Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld2Replicate.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd2ReplicatePost : StructureFaultForm Ld2ReplicatePost.witness := by
  refine StructureOrder.cases Ld2ReplicatePost.exec Ld2ReplicatePost.encode Ld2ReplicatePost.form.seeIndex [4345] ?_
  intro v
  change StructureOrder (structureTargets (Ld2ReplicatePost.encode v)) (Ld2ReplicatePost.program v)
  have eq : structureTargets (Ld2ReplicatePost.encode v) = laneTargets 2 (target v.rt) := by
    unfold structureTargets
    rw [Ld2ReplicatePost.field_rt]
    simp only [Ld2ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld2ReplicatePost.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd3Lane : StructureFaultForm Ld3Lane.witness := by
  refine StructureOrder.cases Ld3Lane.exec Ld3Lane.encode Ld3Lane.form.seeIndex [7, 4346] ?_
  intro v
  change StructureOrder (structureTargets (Ld3Lane.encode v)) (Ld3Lane.program v)
  have eq : structureTargets (Ld3Lane.encode v) = laneTargets 3 (target v.rt) := by
    unfold structureTargets
    rw [Ld3Lane.field_rt]
    simp only [Ld3Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld3Lane.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd3LanePost : StructureFaultForm Ld3LanePost.witness := by
  refine StructureOrder.cases Ld3LanePost.exec Ld3LanePost.encode Ld3LanePost.form.seeIndex [4347] ?_
  intro v
  change StructureOrder (structureTargets (Ld3LanePost.encode v)) (Ld3LanePost.program v)
  have eq : structureTargets (Ld3LanePost.encode v) = laneTargets 3 (target v.rt) := by
    unfold structureTargets
    rw [Ld3LanePost.field_rt]
    simp only [Ld3LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld3LanePost.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd3Replicate : StructureFaultForm Ld3Replicate.witness := by
  refine StructureOrder.cases Ld3Replicate.exec Ld3Replicate.encode Ld3Replicate.form.seeIndex [7, 4348] ?_
  intro v
  change StructureOrder (structureTargets (Ld3Replicate.encode v)) (Ld3Replicate.program v)
  have eq : structureTargets (Ld3Replicate.encode v) = laneTargets 3 (target v.rt) := by
    unfold structureTargets
    rw [Ld3Replicate.field_rt]
    simp only [Ld3Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld3Replicate.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd3ReplicatePost : StructureFaultForm Ld3ReplicatePost.witness := by
  refine StructureOrder.cases Ld3ReplicatePost.exec Ld3ReplicatePost.encode Ld3ReplicatePost.form.seeIndex [4349] ?_
  intro v
  change StructureOrder (structureTargets (Ld3ReplicatePost.encode v)) (Ld3ReplicatePost.program v)
  have eq : structureTargets (Ld3ReplicatePost.encode v) = laneTargets 3 (target v.rt) := by
    unfold structureTargets
    rw [Ld3ReplicatePost.field_rt]
    simp only [Ld3ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld3ReplicatePost.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd4Lane : StructureFaultForm Ld4Lane.witness := by
  refine StructureOrder.cases Ld4Lane.exec Ld4Lane.encode Ld4Lane.form.seeIndex [7, 4350] ?_
  intro v
  change StructureOrder (structureTargets (Ld4Lane.encode v)) (Ld4Lane.program v)
  have eq : structureTargets (Ld4Lane.encode v) = laneTargets 4 (target v.rt) := by
    unfold structureTargets
    rw [Ld4Lane.field_rt]
    simp only [Ld4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld4Lane.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd4LanePost : StructureFaultForm Ld4LanePost.witness := by
  refine StructureOrder.cases Ld4LanePost.exec Ld4LanePost.encode Ld4LanePost.form.seeIndex [4351] ?_
  intro v
  change StructureOrder (structureTargets (Ld4LanePost.encode v)) (Ld4LanePost.program v)
  have eq : structureTargets (Ld4LanePost.encode v) = laneTargets 4 (target v.rt) := by
    unfold structureTargets
    rw [Ld4LanePost.field_rt]
    simp only [Ld4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld4LanePost.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd4Replicate : StructureFaultForm Ld4Replicate.witness := by
  refine StructureOrder.cases Ld4Replicate.exec Ld4Replicate.encode Ld4Replicate.form.seeIndex [7, 4352] ?_
  intro v
  change StructureOrder (structureTargets (Ld4Replicate.encode v)) (Ld4Replicate.program v)
  have eq : structureTargets (Ld4Replicate.encode v) = laneTargets 4 (target v.rt) := by
    unfold structureTargets
    rw [Ld4Replicate.field_rt]
    simp only [Ld4Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld4Replicate.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

private theorem censusLd4ReplicatePost : StructureFaultForm Ld4ReplicatePost.witness := by
  refine StructureOrder.cases Ld4ReplicatePost.exec Ld4ReplicatePost.encode Ld4ReplicatePost.form.seeIndex [4353] ?_
  intro v
  change StructureOrder (structureTargets (Ld4ReplicatePost.encode v)) (Ld4ReplicatePost.program v)
  have eq : structureTargets (Ld4ReplicatePost.encode v) = laneTargets 4 (target v.rt) := by
    unfold structureTargets
    rw [Ld4ReplicatePost.field_rt]
    simp only [Ld4ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  rw [eq]
  unfold Ld4ReplicatePost.program
  split
  · exact StructureOrder.access AccessExit.undefined
  · exact StructureOrder.singleLoad _ _ _ _ _

@[expose] noncomputable def formsStructureSingles : List Form :=
  [Ld2Lane.form,
   Ld2LanePost.form,
   Ld2Replicate.form,
   Ld2ReplicatePost.form,
   Ld3Lane.form,
   Ld3LanePost.form,
   Ld3Replicate.form,
   Ld3ReplicatePost.form,
   Ld4Lane.form,
   Ld4LanePost.form,
   Ld4Replicate.form,
   Ld4ReplicatePost.form]

theorem checkedStructureSingles : CheckedStructure formsStructureSingles := by
  refine CheckedStructure.cons Ld2Lane.witness rfl censusLd2Lane ?_
  refine CheckedStructure.cons Ld2LanePost.witness rfl censusLd2LanePost ?_
  refine CheckedStructure.cons Ld2Replicate.witness rfl censusLd2Replicate ?_
  refine CheckedStructure.cons Ld2ReplicatePost.witness rfl censusLd2ReplicatePost ?_
  refine CheckedStructure.cons Ld3Lane.witness rfl censusLd3Lane ?_
  refine CheckedStructure.cons Ld3LanePost.witness rfl censusLd3LanePost ?_
  refine CheckedStructure.cons Ld3Replicate.witness rfl censusLd3Replicate ?_
  refine CheckedStructure.cons Ld3ReplicatePost.witness rfl censusLd3ReplicatePost ?_
  refine CheckedStructure.cons Ld4Lane.witness rfl censusLd4Lane ?_
  refine CheckedStructure.cons Ld4LanePost.witness rfl censusLd4LanePost ?_
  refine CheckedStructure.cons Ld4Replicate.witness rfl censusLd4Replicate ?_
  refine CheckedStructure.cons Ld4ReplicatePost.witness rfl censusLd4ReplicatePost ?_
  exact CheckedStructure.nil

end
end IsaWitness.Std.Cycle.Proof
