/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Forms.Export
import IsaWitness.Release.Instruction.Lanes.Ld1LanePort
import IsaWitness.Release.Instruction.Lanes.Ld2LanePort
import IsaWitness.Release.Instruction.Lanes.Ld3LanePort
import IsaWitness.Release.Instruction.Lanes.Ld4LanePort
import IsaWitness.Release.Export.UserSplitHigh
import IsaWitness.Release.Export.UserSplitLow
import IsaWitness.ModelIface.Step.Export.UserSplitVector
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Release.Instruction.Lanes
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.LaneFault
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

open IsaWitness.Release.Instruction.Lanes.Split
open IsaWitness.Release.Instruction.Lanes.Split.Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)

/-- The unmapped page faults at the first destination. -/
private theorem firstFault (i : Fin 32) (rest : List (Fin 32)) :
    ∃ s u : State, LaneFault (i :: rest) (projRegs s) u := by
  letI : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
  obtain ⟨u,err,ep,eq⟩ := high_read (u := cleared) rfl rfl
  refine ⟨cleared,u,[],i,rest,rfl,?_,ep,cleared,_,_,_,err,eq⟩
  rw [eq]
  exact ⟨rfl,fun _ _ => rfl⟩

private theorem faultPrefix {s u : State} {n : Nat} {rt : Fin 32}
    (h : LaneFault (laneTargets (n+1) rt) (projRegs s) u) :
    LaneAgree (laneTargets n rt) (projRegs s) (projRegs u) := by
  obtain ⟨pre,i,rest,eq,agree,_⟩ := h
  have len : pre.length ≤ n := by
    have := congrArg List.length eq
    simp only [laneTargets_length, List.length_append, List.length_cons] at this
    omega
  have hpre : pre = (laneTargets n rt).take pre.length := by
    rw [← laneTargets_take n pre.length rt len, eq]
    simp
  refine ⟨agree.1, fun j hj => agree.2 j fun hm => hj ?_⟩
  rw [hpre] at hm
  exact List.mem_of_mem_take hm

theorem ld1LanePost {s u : State} (x : Forms.SimdStructure.Ld1LanePost.Fields)
    (h : LaneFault (structureTargets (Forms.SimdStructure.Ld1LanePost.encode x)) (projRegs s) u) :
    projRegs u = projRegs s := by
  rw [ld1LanePost_schedule] at h
  exact (faultPrefix (n := 0) h).nil_eq

theorem ld2Lane {s u : State} (x : Forms.SimdStructure.Ld2Lane.Fields)
    (h : LaneFault (structureTargets (Forms.SimdStructure.Ld2Lane.encode x)) (projRegs s) u) :
    LaneAgree (laneTargets 1 (targetReg x.rt)) (projRegs s) (projRegs u) := by
  rw [ld2Lane_schedule] at h
  exact (faultPrefix (n := 1) h)

theorem ld3Lane {s u : State} (x : Forms.SimdStructure.Ld3Lane.Fields)
    (h : LaneFault (structureTargets (Forms.SimdStructure.Ld3Lane.encode x)) (projRegs s) u) :
    LaneAgree (laneTargets 2 (targetReg x.rt)) (projRegs s) (projRegs u) := by
  rw [ld3Lane_schedule] at h
  exact (faultPrefix (n := 2) h)

theorem ld4Lane {s u : State} (x : Forms.SimdStructure.Ld4Lane.Fields)
    (h : LaneFault (structureTargets (Forms.SimdStructure.Ld4Lane.encode x)) (projRegs s) u) :
    LaneAgree (laneTargets 3 (targetReg x.rt)) (projRegs s) (projRegs u) := by
  rw [ld4Lane_schedule] at h
  exact (faultPrefix (n := 3) h)

theorem changedBeforeFault {s u : State} {w : BitVec 32} {j : Fin 32}
    (h : LaneFault (structureTargets w) (projRegs s) u)
    (change : (projRegs u).vlow j ≠ (projRegs s).vlow j) :
    ∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
      j ∈ prior ∧ prior ≠ [] ∧ 2 ≤ (structureTargets w).length ∧
      ∃ (r : State) (va : BitVec 64) (n : Nat) (a : AccessDescriptor),
        Mem_read va n a r = .error (.User (.Error_ExceptionTaken ())) u ∧
        projRegs u = projRegs r ∧ (projRegs r).vlow j ≠ (projRegs s).vlow j := by
  obtain ⟨pre,i,rest,eq,agree,_,r,va,n,a,fault,kept⟩ := h
  have mem := agree.changed_mem change
  have pos := List.length_pos_of_mem mem
  refine ⟨pre,i,rest,eq,mem,List.ne_nil_of_mem mem,?_,r,va,n,a,fault,kept,?_⟩
  · rw [eq, List.length_append, List.length_cons]; omega
  · rw [← kept]; exact change

theorem ld1LanePost_sat :
    ∃ (s u : State) (x : Forms.SimdStructure.Ld1LanePost.Fields),
      LaneFault (structureTargets (Forms.SimdStructure.Ld1LanePost.encode x)) (projRegs s) u := by
  let x : Forms.SimdStructure.Ld1LanePost.Fields := ⟨0,31,2,0,1,0,0⟩
  obtain ⟨s,u,h⟩ := firstFault 0 []
  refine ⟨s,u,x,?_⟩
  rw [ld1LanePost_schedule]
  exact h

theorem ld2Lane_sat :
    ∃ (s u : State) (x : Forms.SimdStructure.Ld2Lane.Fields),
      LaneFault (structureTargets (Forms.SimdStructure.Ld2Lane.encode x)) (projRegs s) u := by
  let x : Forms.SimdStructure.Ld2Lane.Fields := ⟨0,2,0,1,0,0⟩
  obtain ⟨s,u,h⟩ := firstFault 0 [1]
  refine ⟨s,u,x,?_⟩
  rw [ld2Lane_schedule]
  exact h

theorem ld3Lane_sat :
    ∃ (s u : State) (x : Forms.SimdStructure.Ld3Lane.Fields),
      LaneFault (structureTargets (Forms.SimdStructure.Ld3Lane.encode x)) (projRegs s) u := by
  let x : Forms.SimdStructure.Ld3Lane.Fields := ⟨0,2,0,1,0,0⟩
  obtain ⟨s,u,h⟩ := firstFault 0 [1,2]
  refine ⟨s,u,x,?_⟩
  rw [ld3Lane_schedule]
  exact h

theorem ld4Lane_sat :
    ∃ (s u : State) (x : Forms.SimdStructure.Ld4Lane.Fields),
      LaneFault (structureTargets (Forms.SimdStructure.Ld4Lane.encode x)) (projRegs s) u := by
  let x : Forms.SimdStructure.Ld4Lane.Fields := ⟨0,2,0,1,0,0⟩
  obtain ⟨s,u,h⟩ := firstFault 0 [1,2,3]
  refine ⟨s,u,x,?_⟩
  rw [ld4Lane_schedule]
  exact h

/-- V0 is cleared by the successful low read and write. The high read then faults. -/
theorem changedBeforeFault_sat :
    ∃ (s u : State) (w : BitVec 32) (j : Fin 32),
      LaneFault (structureTargets w) (projRegs s) u ∧
        (projRegs u).vlow j ≠ (projRegs s).vlow j := by
  let x : Forms.SimdStructure.Ld2Lane.Fields := ⟨0,2,0,1,0,0⟩
  letI : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
  obtain ⟨lo,_,regs,mem⟩ := low_read
  obtain ⟨mid,_,rv,mv⟩ := Leak.Split.clearsWrite lo regs
  obtain ⟨u,err,ep,eq⟩ := high_read rv (mv.trans mem)
  have same : projRegs u = projRegs mid := by rw [eq]; unfold projRegs; rw [rv]
  refine ⟨initial,u,Forms.SimdStructure.Ld2Lane.encode x,0,?_,?_⟩
  · rw [ld2Lane_schedule]
    refine ⟨[0],1,[],rfl,?_,ep,mid,_,_,_,err,same⟩
    rw [eq]
    refine ⟨rfl,?_⟩
    intro j hj
    have ne : j.val ≠ (0 : Fin 32).val := fun h => hj (by simp [Fin.ext h])
    change j.val ≠ 0 at ne
    simp [projRegs, initial, IsaWitness.Std.SimdReg.updateZ, Ne.symm ne]
  · rw [eq]
    decide +kernel

end IsaWitness.Release.Export.LaneFault
