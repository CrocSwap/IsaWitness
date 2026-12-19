/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `St2LanePort` — real `Forms.SimdStructure.St2Lane*` ports (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Release.Instruction.Faults
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

theorem st2Lane_encode_mask (x : Forms.SimdStructure.St2Lane.Fields) :
    Forms.SimdStructure.St2Lane.encode x &&& Forms.SimdStructure.St2Lane.form.mask =
    Forms.SimdStructure.St2Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St2Lane.data rfl x

theorem st2Lane_encode_inj :
    Function.Injective Forms.SimdStructure.St2Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St2Lane.data rfl

theorem st2Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.St2Lane.form.mask =
      Forms.SimdStructure.St2Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.St2Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.St2Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.St2Lane.data rfl w h hr

theorem st2Lane_clearTop (x : Forms.SimdStructure.St2Lane.Fields) :
    (Forms.SimdStructure.St2Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2Lane_loadBit (x : Forms.SimdStructure.St2Lane.Fields) :
    (Forms.SimdStructure.St2Lane.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2Lane_schedule (x : Forms.SimdStructure.St2Lane.Fields) :
    structureTargets (Forms.SimdStructure.St2Lane.encode x) =
    laneTargets 2 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.St2Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.St2Lane.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.St2Lane.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.St2Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.St2Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_st2Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2Lane.encode x)) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (st2Lane_schedule x)

theorem cycle_st2Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_st2Lane split hword x obs

theorem st2LanePost_encode_mask (x : Forms.SimdStructure.St2LanePost.Fields) :
    Forms.SimdStructure.St2LanePost.encode x &&& Forms.SimdStructure.St2LanePost.form.mask =
    Forms.SimdStructure.St2LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St2LanePost.data rfl x

theorem st2LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.St2LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St2LanePost.data rfl

theorem st2LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.St2LanePost.form.mask =
      Forms.SimdStructure.St2LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.St2LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.St2LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.St2LanePost.data rfl w h hr

theorem st2LanePost_clearTop (x : Forms.SimdStructure.St2LanePost.Fields) :
    (Forms.SimdStructure.St2LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St2LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2LanePost_loadBit (x : Forms.SimdStructure.St2LanePost.Fields) :
    (Forms.SimdStructure.St2LanePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St2LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st2LanePost_schedule (x : Forms.SimdStructure.St2LanePost.Fields) :
    structureTargets (Forms.SimdStructure.St2LanePost.encode x) =
    laneTargets 2 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.St2LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.St2LanePost.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.St2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.St2LanePost.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.St2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.St2LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.St2LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_st2LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2LanePost.encode x)) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (st2LanePost_schedule x)

theorem cycle_st2LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St2LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St2LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_st2LanePost split hword x obs

end IsaWitness.Release.Instruction.Faults
