/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEncodings

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryLd2` — LD2 single-structure entry bounds (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

private theorem rt_extract_lane2 (v : Ld2Lane.Fields) :
    (Ld2Lane.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld2Lane.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_post2 (v : Ld2LanePost.Fields) :
    (Ld2LanePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld2LanePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_rep2 (v : Ld2Replicate.Fields) :
    (Ld2Replicate.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld2Replicate.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_repPost2 (v : Ld2ReplicatePost.Fields) :
    (Ld2ReplicatePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld2ReplicatePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem schedule_Ld2Lane (v : Ld2Lane.Fields) :
    structureTargets (Ld2Lane.encode v) = laneTargets 2 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_lane2]
  simp only [Ld2Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld2LanePost (v : Ld2LanePost.Fields) :
    structureTargets (Ld2LanePost.encode v) = laneTargets 2 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_post2]
  simp only [Ld2LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld2Replicate (v : Ld2Replicate.Fields) :
    structureTargets (Ld2Replicate.encode v) = laneTargets 2 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_rep2]
  simp only [Ld2Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld2ReplicatePost (v : Ld2ReplicatePost.Fields) :
    structureTargets (Ld2ReplicatePost.encode v) = laneTargets 2 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_repPost2]
  simp only [Ld2ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem StructureEntry.ld2Lane
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2Lane.Fields) (obs : cycleA64Word s = some (Ld2Lane.encode v)) :
    LaneAgree [targetReg v.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (schedule_Ld2Lane v)

theorem StructureEntry.ld2LanePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2LanePost.Fields) (obs : cycleA64Word s = some (Ld2LanePost.encode v)) :
    LaneAgree [targetReg v.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (schedule_Ld2LanePost v)

theorem StructureEntry.ld2Replicate
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2Replicate.Fields) (obs : cycleA64Word s = some (Ld2Replicate.encode v)) :
    LaneAgree [targetReg v.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (schedule_Ld2Replicate v)

theorem StructureEntry.ld2ReplicatePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2ReplicatePost.Fields) (obs : cycleA64Word s = some (Ld2ReplicatePost.encode v)) :
    LaneAgree [targetReg v.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (schedule_Ld2ReplicatePost v)

end IsaWitness.Cycle.Proof.User.Lanes
