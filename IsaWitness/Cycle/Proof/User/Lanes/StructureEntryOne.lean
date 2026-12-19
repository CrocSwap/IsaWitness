/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEncodings

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryOne` — LD1 single-structure entry bounds (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

private theorem rt_extract_lane1 (v : Ld1Lane.Fields) :
    (Ld1Lane.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld1Lane.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_post1 (v : Ld1LanePost.Fields) :
    (Ld1LanePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld1LanePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_rep1 (v : Ld1Replicate.Fields) :
    (Ld1Replicate.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld1Replicate.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_repPost1 (v : Ld1ReplicatePost.Fields) :
    (Ld1ReplicatePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld1ReplicatePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem schedule_Ld1Lane (v : Ld1Lane.Fields) :
    structureTargets (Ld1Lane.encode v) = laneTargets 1 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_lane1]
  simp only [Ld1Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld1LanePost (v : Ld1LanePost.Fields) :
    structureTargets (Ld1LanePost.encode v) = laneTargets 1 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_post1]
  simp only [Ld1LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld1Replicate (v : Ld1Replicate.Fields) :
    structureTargets (Ld1Replicate.encode v) = laneTargets 1 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_rep1]
  simp only [Ld1Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld1ReplicatePost (v : Ld1ReplicatePost.Fields) :
    structureTargets (Ld1ReplicatePost.encode v) = laneTargets 1 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_repPost1]
  simp only [Ld1ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem StructureEntry.ld1Lane
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1Lane.Fields) (obs : cycleA64Word s = some (Ld1Lane.encode v)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (schedule_Ld1Lane v)

theorem StructureEntry.ld1LanePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1LanePost.Fields) (obs : cycleA64Word s = some (Ld1LanePost.encode v)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (schedule_Ld1LanePost v)

theorem StructureEntry.ld1Replicate
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1Replicate.Fields) (obs : cycleA64Word s = some (Ld1Replicate.encode v)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (schedule_Ld1Replicate v)

theorem StructureEntry.ld1ReplicatePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1ReplicatePost.Fields) (obs : cycleA64Word s = some (Ld1ReplicatePost.encode v)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (schedule_Ld1ReplicatePost v)

end IsaWitness.Cycle.Proof.User.Lanes
