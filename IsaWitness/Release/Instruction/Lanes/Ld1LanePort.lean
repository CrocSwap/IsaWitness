/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `Ld1LanePort` — real `Forms.SimdStructure.Ld1*` ports (D1120) -/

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

theorem ld1Lane_encode_mask (x : Forms.SimdStructure.Ld1Lane.Fields) :
    Forms.SimdStructure.Ld1Lane.encode x &&& Forms.SimdStructure.Ld1Lane.form.mask =
    Forms.SimdStructure.Ld1Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld1Lane.data rfl x

theorem ld1Lane_encode_inj :
    Function.Injective Forms.SimdStructure.Ld1Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld1Lane.data rfl

theorem ld1Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld1Lane.form.mask =
      Forms.SimdStructure.Ld1Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld1Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld1Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld1Lane.data rfl w h hr

theorem ld1Lane_clearTop (x : Forms.SimdStructure.Ld1Lane.Fields) :
    (Forms.SimdStructure.Ld1Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld1Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld1Lane_schedule (x : Forms.SimdStructure.Ld1Lane.Fields) :
    structureTargets (Forms.SimdStructure.Ld1Lane.encode x) =
    laneTargets 1 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld1Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld1Lane.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld1Lane.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld1Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld1Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld1Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld1Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1Lane.encode x)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (ld1Lane_schedule x)

theorem cycle_ld1Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact structureEntry_ld1Lane split hword x obs

theorem ld1LanePost_encode_mask (x : Forms.SimdStructure.Ld1LanePost.Fields) :
    Forms.SimdStructure.Ld1LanePost.encode x &&& Forms.SimdStructure.Ld1LanePost.form.mask =
    Forms.SimdStructure.Ld1LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld1LanePost.data rfl x

theorem ld1LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld1LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld1LanePost.data rfl

theorem ld1LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld1LanePost.form.mask =
      Forms.SimdStructure.Ld1LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld1LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld1LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld1LanePost.data rfl w h hr

theorem ld1LanePost_clearTop (x : Forms.SimdStructure.Ld1LanePost.Fields) :
    (Forms.SimdStructure.Ld1LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld1LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld1LanePost_schedule (x : Forms.SimdStructure.Ld1LanePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld1LanePost.encode x) =
    laneTargets 1 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld1LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld1LanePost.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld1LanePost.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld1LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld1LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld1LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1LanePost.encode x)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (ld1LanePost_schedule x)

theorem cycle_ld1LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact structureEntry_ld1LanePost split hword x obs

theorem ld1Replicate_encode_mask (x : Forms.SimdStructure.Ld1Replicate.Fields) :
    Forms.SimdStructure.Ld1Replicate.encode x &&& Forms.SimdStructure.Ld1Replicate.form.mask =
    Forms.SimdStructure.Ld1Replicate.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld1Replicate.data rfl x

theorem ld1Replicate_encode_inj :
    Function.Injective Forms.SimdStructure.Ld1Replicate.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld1Replicate.data rfl

theorem ld1Replicate_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld1Replicate.form.mask =
      Forms.SimdStructure.Ld1Replicate.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld1Replicate.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld1Replicate.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld1Replicate.data rfl w h hr

theorem ld1Replicate_clearTop (x : Forms.SimdStructure.Ld1Replicate.Fields) :
    (Forms.SimdStructure.Ld1Replicate.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld1Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld1Replicate_schedule (x : Forms.SimdStructure.Ld1Replicate.Fields) :
    structureTargets (Forms.SimdStructure.Ld1Replicate.encode x) =
    laneTargets 1 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld1Replicate.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld1Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld1Replicate.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld1Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld1Replicate.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld1Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld1Replicate.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld1Replicate.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld1Replicate (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1Replicate.encode x)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (ld1Replicate_schedule x)

theorem cycle_ld1Replicate_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1Replicate.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact structureEntry_ld1Replicate split hword x obs

theorem ld1ReplicatePost_encode_mask (x : Forms.SimdStructure.Ld1ReplicatePost.Fields) :
    Forms.SimdStructure.Ld1ReplicatePost.encode x &&&
    Forms.SimdStructure.Ld1ReplicatePost.form.mask =
    Forms.SimdStructure.Ld1ReplicatePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld1ReplicatePost.data rfl x

theorem ld1ReplicatePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld1ReplicatePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld1ReplicatePost.data rfl

theorem ld1ReplicatePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld1ReplicatePost.form.mask =
      Forms.SimdStructure.Ld1ReplicatePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld1ReplicatePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld1ReplicatePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld1ReplicatePost.data rfl w h hr

theorem ld1ReplicatePost_clearTop (x : Forms.SimdStructure.Ld1ReplicatePost.Fields) :
    (Forms.SimdStructure.Ld1ReplicatePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld1ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld1ReplicatePost_schedule (x : Forms.SimdStructure.Ld1ReplicatePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld1ReplicatePost.encode x) =
    laneTargets 1 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld1ReplicatePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld1ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld1ReplicatePost.encode x).getLsbD 13 = false := by
    simp only [Forms.SimdStructure.Ld1ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld1ReplicatePost.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld1ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld1ReplicatePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld1ReplicatePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld1ReplicatePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1ReplicatePost.encode x)) :
    projRegs t = projRegs s :=
  h.singleTarget hword obs (ld1ReplicatePost_schedule x)

theorem cycle_ld1ReplicatePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld1ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld1ReplicatePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact structureEntry_ld1ReplicatePost split hword x obs

end IsaWitness.Release.Instruction.Lanes
