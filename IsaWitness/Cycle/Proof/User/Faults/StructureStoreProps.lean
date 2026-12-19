/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderDefs
public import IsaWitness.Cycle.Proof.User.Faults.StructureStoreEncodings

/-! # User Lane L5B (`M3`): `StructureStoreProps` — bit invariants for 16 St1–St4 forms (D1124) -/

@[expose] public section

open IsaWitness.Std
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem formsStructureStores_disjoint_loads :
    ∀ f ∈ formsStructureStores, f ∉ formsStructureLoads := by
  decide +kernel

theorem clearTop_st1Mult (v : St1Mult.Fields) : (St1Mult.encode v).getLsbD 31 = false := by
  simp only [St1Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st2Mult (v : St2Mult.Fields) : (St2Mult.encode v).getLsbD 31 = false := by
  simp only [St2Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st3Mult (v : St3Mult.Fields) : (St3Mult.encode v).getLsbD 31 = false := by
  simp only [St3Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st4Mult (v : St4Mult.Fields) : (St4Mult.encode v).getLsbD 31 = false := by
  simp only [St4Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st1MultPost (v : St1MultPost.Fields) :
    (St1MultPost.encode v).getLsbD 31 = false := by
  simp only [St1MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st2MultPost (v : St2MultPost.Fields) :
    (St2MultPost.encode v).getLsbD 31 = false := by
  simp only [St2MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st3MultPost (v : St3MultPost.Fields) :
    (St3MultPost.encode v).getLsbD 31 = false := by
  simp only [St3MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st4MultPost (v : St4MultPost.Fields) :
    (St4MultPost.encode v).getLsbD 31 = false := by
  simp only [St4MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st1Lane (v : St1Lane.Fields) : (St1Lane.encode v).getLsbD 31 = false := by
  simp only [St1Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st2Lane (v : St2Lane.Fields) : (St2Lane.encode v).getLsbD 31 = false := by
  simp only [St2Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st3Lane (v : St3Lane.Fields) : (St3Lane.encode v).getLsbD 31 = false := by
  simp only [St3Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st4Lane (v : St4Lane.Fields) : (St4Lane.encode v).getLsbD 31 = false := by
  simp only [St4Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st1LanePost (v : St1LanePost.Fields) :
    (St1LanePost.encode v).getLsbD 31 = false := by
  simp only [St1LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st2LanePost (v : St2LanePost.Fields) :
    (St2LanePost.encode v).getLsbD 31 = false := by
  simp only [St2LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st3LanePost (v : St3LanePost.Fields) :
    (St3LanePost.encode v).getLsbD 31 = false := by
  simp only [St3LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem clearTop_st4LanePost (v : St4LanePost.Fields) :
    (St4LanePost.encode v).getLsbD 31 = false := by
  simp only [St4LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st1Mult (v : St1Mult.Fields) : (St1Mult.encode v).getLsbD 22 = false := by
  simp only [St1Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st2Mult (v : St2Mult.Fields) : (St2Mult.encode v).getLsbD 22 = false := by
  simp only [St2Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st3Mult (v : St3Mult.Fields) : (St3Mult.encode v).getLsbD 22 = false := by
  simp only [St3Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st4Mult (v : St4Mult.Fields) : (St4Mult.encode v).getLsbD 22 = false := by
  simp only [St4Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st1MultPost (v : St1MultPost.Fields) :
    (St1MultPost.encode v).getLsbD 22 = false := by
  simp only [St1MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st2MultPost (v : St2MultPost.Fields) :
    (St2MultPost.encode v).getLsbD 22 = false := by
  simp only [St2MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st3MultPost (v : St3MultPost.Fields) :
    (St3MultPost.encode v).getLsbD 22 = false := by
  simp only [St3MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st4MultPost (v : St4MultPost.Fields) :
    (St4MultPost.encode v).getLsbD 22 = false := by
  simp only [St4MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st1Lane (v : St1Lane.Fields) : (St1Lane.encode v).getLsbD 22 = false := by
  simp only [St1Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st2Lane (v : St2Lane.Fields) : (St2Lane.encode v).getLsbD 22 = false := by
  simp only [St2Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st3Lane (v : St3Lane.Fields) : (St3Lane.encode v).getLsbD 22 = false := by
  simp only [St3Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st4Lane (v : St4Lane.Fields) : (St4Lane.encode v).getLsbD 22 = false := by
  simp only [St4Lane.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st1LanePost (v : St1LanePost.Fields) :
    (St1LanePost.encode v).getLsbD 22 = false := by
  simp only [St1LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st2LanePost (v : St2LanePost.Fields) :
    (St2LanePost.encode v).getLsbD 22 = false := by
  simp only [St2LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st3LanePost (v : St3LanePost.Fields) :
    (St3LanePost.encode v).getLsbD 22 = false := by
  simp only [St3LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

theorem loadBit_st4LanePost (v : St4LanePost.Fields) :
    (St4LanePost.encode v).getLsbD 22 = false := by
  simp only [St4LanePost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})

end IsaWitness.Cycle.Proof.User.Faults
