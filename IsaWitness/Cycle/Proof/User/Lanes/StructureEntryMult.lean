/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEncodingsMult

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryMult` — multiple-structure load entry bounds (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

/-- Any multiple-structure load (bit 24 clear) changes at most 4 consecutive vector registers. -/
theorem StructureEntry.multBound (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    {w : BitVec 32} (obs : cycleA64Word s = some w) (hbit24 : w.getLsbD 24 = false) :
    let rt := targetReg (w.extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  obtain ⟨word, actual, _, hbound⟩ := h.wordBound_of_reach hword
  cases Option.some.inj (actual.symm.trans obs)
  simpa only [hbit24, Bool.false_eq_true, ↓reduceIte] using hbound

private theorem rt_ld1Mult (v : Ld1Mult.Fields) :
    (Ld1Mult.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld1Mult.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld2Mult (v : Ld2Mult.Fields) :
    (Ld2Mult.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld2Mult.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld3Mult (v : Ld3Mult.Fields) :
    (Ld3Mult.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld3Mult.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld4Mult (v : Ld4Mult.Fields) :
    (Ld4Mult.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld4Mult.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld1MultPost (v : Ld1MultPost.Fields) :
    (Ld1MultPost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld1MultPost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld2MultPost (v : Ld2MultPost.Fields) :
    (Ld2MultPost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld2MultPost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld3MultPost (v : Ld3MultPost.Fields) :
    (Ld3MultPost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld3MultPost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem rt_ld4MultPost (v : Ld4MultPost.Fields) :
    (Ld4MultPost.encode v).extractLsb' 0 5 = v.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ld4MultPost.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem StructureEntry.ld1Mult (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1Mult.Fields) (obs : cycleA64Word s = some (Ld1Mult.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld1Mult.encode v).getLsbD 24 = false := by
    simp only [Ld1Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld1Mult] using h.multBound hword obs hb

theorem StructureEntry.ld2Mult (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2Mult.Fields) (obs : cycleA64Word s = some (Ld2Mult.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld2Mult.encode v).getLsbD 24 = false := by
    simp only [Ld2Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld2Mult] using h.multBound hword obs hb

theorem StructureEntry.ld3Mult (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3Mult.Fields) (obs : cycleA64Word s = some (Ld3Mult.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld3Mult.encode v).getLsbD 24 = false := by
    simp only [Ld3Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld3Mult] using h.multBound hword obs hb

theorem StructureEntry.ld4Mult (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4Mult.Fields) (obs : cycleA64Word s = some (Ld4Mult.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld4Mult.encode v).getLsbD 24 = false := by
    simp only [Ld4Mult.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld4Mult] using h.multBound hword obs hb

theorem StructureEntry.ld1MultPost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1MultPost.Fields) (obs : cycleA64Word s = some (Ld1MultPost.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld1MultPost.encode v).getLsbD 24 = false := by
    simp only [Ld1MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld1MultPost] using h.multBound hword obs hb

theorem StructureEntry.ld2MultPost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2MultPost.Fields) (obs : cycleA64Word s = some (Ld2MultPost.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld2MultPost.encode v).getLsbD 24 = false := by
    simp only [Ld2MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld2MultPost] using h.multBound hword obs hb

theorem StructureEntry.ld3MultPost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3MultPost.Fields) (obs : cycleA64Word s = some (Ld3MultPost.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld3MultPost.encode v).getLsbD 24 = false := by
    simp only [Ld3MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld3MultPost] using h.multBound hword obs hb

theorem StructureEntry.ld4MultPost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4MultPost.Fields) (obs : cycleA64Word s = some (Ld4MultPost.encode v)) :
    let rt := targetReg v.rt
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) := by
  have hb : (Ld4MultPost.encode v).getLsbD 24 = false := by
    simp only [Ld4MultPost.encode, BitVec.getLsbD_append]; simp (config := {decide := true})
  simpa only [rt_ld4MultPost] using h.multBound hword obs hb

end IsaWitness.Cycle.Proof.User.Lanes
