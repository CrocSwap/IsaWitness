/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `St1LanePort` — real `Forms.SimdStructure.St1Lane*` ports (D1124) -/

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

theorem st1Lane_encode_mask (x : Forms.SimdStructure.St1Lane.Fields) :
    Forms.SimdStructure.St1Lane.encode x &&& Forms.SimdStructure.St1Lane.form.mask =
    Forms.SimdStructure.St1Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St1Lane.data rfl x

theorem st1Lane_encode_inj :
    Function.Injective Forms.SimdStructure.St1Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St1Lane.data rfl

theorem st1Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.St1Lane.form.mask =
      Forms.SimdStructure.St1Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.St1Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.St1Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.St1Lane.data rfl w h hr

theorem st1Lane_clearTop (x : Forms.SimdStructure.St1Lane.Fields) :
    (Forms.SimdStructure.St1Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1Lane_loadBit (x : Forms.SimdStructure.St1Lane.Fields) :
    (Forms.SimdStructure.St1Lane.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1Lane_schedule (x : Forms.SimdStructure.St1Lane.Fields) :
    structureTargets (Forms.SimdStructure.St1Lane.encode x) =
    laneTargets 1 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.St1Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.St1Lane.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.St1Lane.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.St1Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.St1Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_st1Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1Lane.encode x)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (st1Lane_schedule x)

theorem cycle_st1Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact structureEntry_st1Lane split hword x obs

theorem st1LanePost_encode_mask (x : Forms.SimdStructure.St1LanePost.Fields) :
    Forms.SimdStructure.St1LanePost.encode x &&& Forms.SimdStructure.St1LanePost.form.mask =
    Forms.SimdStructure.St1LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St1LanePost.data rfl x

theorem st1LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.St1LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St1LanePost.data rfl

theorem st1LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.St1LanePost.form.mask =
      Forms.SimdStructure.St1LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.St1LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.St1LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.St1LanePost.data rfl w h hr

theorem st1LanePost_clearTop (x : Forms.SimdStructure.St1LanePost.Fields) :
    (Forms.SimdStructure.St1LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St1LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1LanePost_loadBit (x : Forms.SimdStructure.St1LanePost.Fields) :
    (Forms.SimdStructure.St1LanePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St1LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st1LanePost_schedule (x : Forms.SimdStructure.St1LanePost.Fields) :
    structureTargets (Forms.SimdStructure.St1LanePost.encode x) =
    laneTargets 1 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.St1LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.St1LanePost.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.St1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.St1LanePost.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.St1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.St1LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.St1LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_st1LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1LanePost.encode x)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (st1LanePost_schedule x)

theorem cycle_st1LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St1LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St1LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact structureEntry_st1LanePost split hword x obs

end IsaWitness.Release.Instruction.Faults
