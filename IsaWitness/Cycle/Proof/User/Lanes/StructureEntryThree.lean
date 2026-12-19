/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEncodings

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryThree` — LD3 single-structure entry bounds (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

private theorem rt_extract_lane3 (v : Ld3Lane.Fields) :
    (Ld3Lane.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld3Lane.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_post3 (v : Ld3LanePost.Fields) :
    (Ld3LanePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld3LanePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_rep3 (v : Ld3Replicate.Fields) :
    (Ld3Replicate.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld3Replicate.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_repPost3 (v : Ld3ReplicatePost.Fields) :
    (Ld3ReplicatePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld3ReplicatePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem schedule_Ld3Lane (v : Ld3Lane.Fields) :
    structureTargets (Ld3Lane.encode v) = laneTargets 3 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_lane3]
  simp only [Ld3Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld3LanePost (v : Ld3LanePost.Fields) :
    structureTargets (Ld3LanePost.encode v) = laneTargets 3 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_post3]
  simp only [Ld3LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld3Replicate (v : Ld3Replicate.Fields) :
    structureTargets (Ld3Replicate.encode v) = laneTargets 3 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_rep3]
  simp only [Ld3Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld3ReplicatePost (v : Ld3ReplicatePost.Fields) :
    structureTargets (Ld3ReplicatePost.encode v) = laneTargets 3 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_repPost3]
  simp only [Ld3ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem StructureEntry.ld3Lane
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3Lane.Fields) (obs : cycleA64Word s = some (Ld3Lane.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (schedule_Ld3Lane v)

theorem StructureEntry.ld3LanePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3LanePost.Fields) (obs : cycleA64Word s = some (Ld3LanePost.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (schedule_Ld3LanePost v)

theorem StructureEntry.ld3Replicate
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3Replicate.Fields) (obs : cycleA64Word s = some (Ld3Replicate.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (schedule_Ld3Replicate v)

theorem StructureEntry.ld3ReplicatePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3ReplicatePost.Fields) (obs : cycleA64Word s = some (Ld3ReplicatePost.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (schedule_Ld3ReplicatePost v)

end IsaWitness.Cycle.Proof.User.Lanes
