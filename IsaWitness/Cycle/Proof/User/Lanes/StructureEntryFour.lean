/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEncodings

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryFour` — LD4 single-structure entry bounds (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

private theorem rt_extract_lane4 (v : Ld4Lane.Fields) :
    (Ld4Lane.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld4Lane.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_post4 (v : Ld4LanePost.Fields) :
    (Ld4LanePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld4LanePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_rep4 (v : Ld4Replicate.Fields) :
    (Ld4Replicate.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld4Replicate.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_extract_repPost4 (v : Ld4ReplicatePost.Fields) :
    (Ld4ReplicatePost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld4ReplicatePost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem schedule_Ld4Lane (v : Ld4Lane.Fields) :
    structureTargets (Ld4Lane.encode v) = laneTargets 4 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_lane4]
  simp only [Ld4Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld4LanePost (v : Ld4LanePost.Fields) :
    structureTargets (Ld4LanePost.encode v) = laneTargets 4 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_post4]
  simp only [Ld4LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld4Replicate (v : Ld4Replicate.Fields) :
    structureTargets (Ld4Replicate.encode v) = laneTargets 4 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_rep4]
  simp only [Ld4Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem schedule_Ld4ReplicatePost (v : Ld4ReplicatePost.Fields) :
    structureTargets (Ld4ReplicatePost.encode v) = laneTargets 4 (targetReg v.rt) := by
  unfold structureTargets
  rw [rt_extract_repPost4]
  simp only [Ld4ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem StructureEntry.ld4Lane
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4Lane.Fields) (obs : cycleA64Word s = some (Ld4Lane.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt),
      nextVectorReg (nextVectorReg (targetReg v.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (schedule_Ld4Lane v)

theorem StructureEntry.ld4LanePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4LanePost.Fields) (obs : cycleA64Word s = some (Ld4LanePost.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt),
      nextVectorReg (nextVectorReg (targetReg v.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (schedule_Ld4LanePost v)

theorem StructureEntry.ld4Replicate
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4Replicate.Fields) (obs : cycleA64Word s = some (Ld4Replicate.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt),
      nextVectorReg (nextVectorReg (targetReg v.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (schedule_Ld4Replicate v)

theorem StructureEntry.ld4ReplicatePost
    (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4ReplicatePost.Fields) (obs : cycleA64Word s = some (Ld4ReplicatePost.encode v)) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt),
      nextVectorReg (nextVectorReg (targetReg v.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (schedule_Ld4ReplicatePost v)

end IsaWitness.Cycle.Proof.User.Lanes
