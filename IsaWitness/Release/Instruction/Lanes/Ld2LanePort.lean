/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `Ld2LanePort` — real `Forms.SimdStructure.Ld2*` ports (D1120) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Release.Instruction.Lanes
open IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

theorem ld2Lane_encode_mask (x : Forms.SimdStructure.Ld2Lane.Fields) :
    Forms.SimdStructure.Ld2Lane.encode x &&& Forms.SimdStructure.Ld2Lane.form.mask =
    Forms.SimdStructure.Ld2Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld2Lane.data rfl x

theorem ld2Lane_encode_inj :
    Function.Injective Forms.SimdStructure.Ld2Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld2Lane.data rfl

theorem ld2Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld2Lane.form.mask =
      Forms.SimdStructure.Ld2Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld2Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld2Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld2Lane.data rfl w h hr

theorem ld2Lane_clearTop (x : Forms.SimdStructure.Ld2Lane.Fields) :
    (Forms.SimdStructure.Ld2Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld2Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2Lane_schedule (x : Forms.SimdStructure.Ld2Lane.Fields) :
    structureTargets (Forms.SimdStructure.Ld2Lane.encode x) =
    laneTargets 2 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld2Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld2Lane.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld2Lane.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld2Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld2Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld2Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2Lane.encode x)) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (ld2Lane_schedule x)

theorem cycle_ld2Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld2Lane split hword x obs

theorem ld2LanePost_encode_mask (x : Forms.SimdStructure.Ld2LanePost.Fields) :
    Forms.SimdStructure.Ld2LanePost.encode x &&& Forms.SimdStructure.Ld2LanePost.form.mask =
    Forms.SimdStructure.Ld2LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld2LanePost.data rfl x

theorem ld2LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld2LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld2LanePost.data rfl

theorem ld2LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld2LanePost.form.mask =
      Forms.SimdStructure.Ld2LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld2LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld2LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld2LanePost.data rfl w h hr

theorem ld2LanePost_clearTop (x : Forms.SimdStructure.Ld2LanePost.Fields) :
    (Forms.SimdStructure.Ld2LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld2LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2LanePost_schedule (x : Forms.SimdStructure.Ld2LanePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld2LanePost.encode x) =
    laneTargets 2 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld2LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld2LanePost.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld2LanePost.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld2LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld2LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld2LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld2LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2LanePost.encode x)) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (ld2LanePost_schedule x)

theorem cycle_ld2LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld2LanePost split hword x obs

theorem ld2Replicate_encode_mask (x : Forms.SimdStructure.Ld2Replicate.Fields) :
    Forms.SimdStructure.Ld2Replicate.encode x &&& Forms.SimdStructure.Ld2Replicate.form.mask =
    Forms.SimdStructure.Ld2Replicate.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld2Replicate.data rfl x

theorem ld2Replicate_encode_inj :
    Function.Injective Forms.SimdStructure.Ld2Replicate.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld2Replicate.data rfl

theorem ld2Replicate_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld2Replicate.form.mask =
      Forms.SimdStructure.Ld2Replicate.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld2Replicate.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld2Replicate.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld2Replicate.data rfl w h hr

theorem ld2Replicate_clearTop (x : Forms.SimdStructure.Ld2Replicate.Fields) :
    (Forms.SimdStructure.Ld2Replicate.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld2Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2Replicate_schedule (x : Forms.SimdStructure.Ld2Replicate.Fields) :
    structureTargets (Forms.SimdStructure.Ld2Replicate.encode x) =
    laneTargets 2 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld2Replicate.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld2Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld2Replicate.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld2Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld2Replicate.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld2Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld2Replicate.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld2Replicate.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld2Replicate (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2Replicate.encode x)) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (ld2Replicate_schedule x)

theorem cycle_ld2Replicate_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2Replicate.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld2Replicate split hword x obs

theorem ld2ReplicatePost_encode_mask (x : Forms.SimdStructure.Ld2ReplicatePost.Fields) :
    Forms.SimdStructure.Ld2ReplicatePost.encode x &&&
    Forms.SimdStructure.Ld2ReplicatePost.form.mask =
    Forms.SimdStructure.Ld2ReplicatePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld2ReplicatePost.data rfl x

theorem ld2ReplicatePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld2ReplicatePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld2ReplicatePost.data rfl

theorem ld2ReplicatePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld2ReplicatePost.form.mask =
      Forms.SimdStructure.Ld2ReplicatePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld2ReplicatePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld2ReplicatePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld2ReplicatePost.data rfl w h hr

theorem ld2ReplicatePost_clearTop (x : Forms.SimdStructure.Ld2ReplicatePost.Fields) :
    (Forms.SimdStructure.Ld2ReplicatePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld2ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld2ReplicatePost_schedule (x : Forms.SimdStructure.Ld2ReplicatePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld2ReplicatePost.encode x) =
    laneTargets 2 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld2ReplicatePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld2ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld2ReplicatePost.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld2ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld2ReplicatePost.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld2ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld2ReplicatePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld2ReplicatePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld2ReplicatePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2ReplicatePost.encode x)) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) :=
  h.twoTargets hword obs (ld2ReplicatePost_schedule x)

theorem cycle_ld2ReplicatePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld2ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld2ReplicatePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld2ReplicatePost split hword x obs

end IsaWitness.Release.Instruction.Lanes
