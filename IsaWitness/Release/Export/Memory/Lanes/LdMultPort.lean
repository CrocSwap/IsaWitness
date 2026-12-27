/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureAbortPc
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryMult
public import IsaWitness.Cycle.Export.UserLaneFacts
public import IsaWitness.Cycle.Interface.UserSimdStruct
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `LdMultPort` — real `Forms.SimdStructure.Ld{1..4}*` mult ports -/

open IsaWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

theorem ld1Mult_bit24_false (x : Forms.SimdStructure.Ld1.Fields) :
    (Forms.SimdStructure.Ld1.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld1Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld1.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld1Mult_bit24_false x)

theorem ld1MultPost_bit24_false (x : Forms.SimdStructure.Ld1MultiplePost.Fields) :
    (Forms.SimdStructure.Ld1MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld1MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2Mult_bit24_false (x : Forms.SimdStructure.Ld2.Fields) :
    (Forms.SimdStructure.Ld2.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld2Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld2.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld2Mult_bit24_false x)

theorem ld2MultPost_bit24_false (x : Forms.SimdStructure.Ld2MultiplePost.Fields) :
    (Forms.SimdStructure.Ld2MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld2MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3Mult_bit24_false (x : Forms.SimdStructure.Ld3.Fields) :
    (Forms.SimdStructure.Ld3.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld3Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld3.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld3Mult_bit24_false x)

theorem ld3MultPost_bit24_false (x : Forms.SimdStructure.Ld3MultiplePost.Fields) :
    (Forms.SimdStructure.Ld3MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld3MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4Mult_bit24_false (x : Forms.SimdStructure.Ld4.Fields) :
    (Forms.SimdStructure.Ld4.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_ld4Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.Ld4.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (ld4Mult_bit24_false x)

theorem ld4MultPost_bit24_false (x : Forms.SimdStructure.Ld4MultiplePost.Fields) :
    (Forms.SimdStructure.Ld4MultiplePost.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.Ld4MultiplePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

end IsaWitness.Release.Export.Memory.Lanes
