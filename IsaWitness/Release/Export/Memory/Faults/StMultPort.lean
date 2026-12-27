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

/-! # User Lane L5B (`M3`): `StMultPort` — real `Forms.SimdStructure.St{1..4}*` mult ports -/

open IsaWitness
open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Release.Export.Memory.Faults
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

theorem st1Mult_bit24_false (x : Forms.SimdStructure.St1.Fields) :
    (Forms.SimdStructure.St1.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St1.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st1Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St1.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st1Mult_bit24_false x)

theorem st2Mult_bit24_false (x : Forms.SimdStructure.St2.Fields) :
    (Forms.SimdStructure.St2.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St2.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st2Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St2.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st2Mult_bit24_false x)

theorem st3Mult_bit24_false (x : Forms.SimdStructure.St3.Fields) :
    (Forms.SimdStructure.St3.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St3.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st3Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St3.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St3.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St3.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st3Mult_bit24_false x)

theorem st4Mult_bit24_false (x : Forms.SimdStructure.St4.Fields) :
    (Forms.SimdStructure.St4.encode x).getLsbD 24 = false := by
  simp only [Forms.SimdStructure.St4.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem structureEntry_st4Mult_form (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4.encode x)) :
    let rt := targetReg ((Forms.SimdStructure.St4.encode x).extractLsb' 0 5)
    LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3]
      (projRegs s) (projRegs t) :=
  h.multBound hword obs (st4Mult_bit24_false x)

end IsaWitness.Release.Export.Memory.Faults
