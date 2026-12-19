/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `Ld3LanePort` — real `Forms.SimdStructure.Ld3*` ports (D1120) -/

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

theorem ld3Lane_encode_mask (x : Forms.SimdStructure.Ld3Lane.Fields) :
    Forms.SimdStructure.Ld3Lane.encode x &&& Forms.SimdStructure.Ld3Lane.form.mask =
    Forms.SimdStructure.Ld3Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld3Lane.data rfl x

theorem ld3Lane_encode_inj :
    Function.Injective Forms.SimdStructure.Ld3Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld3Lane.data rfl

theorem ld3Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld3Lane.form.mask =
      Forms.SimdStructure.Ld3Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld3Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld3Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld3Lane.data rfl w h hr

theorem ld3Lane_clearTop (x : Forms.SimdStructure.Ld3Lane.Fields) :
    (Forms.SimdStructure.Ld3Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld3Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3Lane_schedule (x : Forms.SimdStructure.Ld3Lane.Fields) :
    structureTargets (Forms.SimdStructure.Ld3Lane.encode x) =
    laneTargets 3 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld3Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld3Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld3Lane.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld3Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld3Lane.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld3Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld3Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld3Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld3Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3Lane.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (ld3Lane_schedule x)

theorem cycle_ld3Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld3Lane split hword x obs

theorem ld3LanePost_encode_mask (x : Forms.SimdStructure.Ld3LanePost.Fields) :
    Forms.SimdStructure.Ld3LanePost.encode x &&& Forms.SimdStructure.Ld3LanePost.form.mask =
    Forms.SimdStructure.Ld3LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld3LanePost.data rfl x

theorem ld3LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld3LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld3LanePost.data rfl

theorem ld3LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld3LanePost.form.mask =
      Forms.SimdStructure.Ld3LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld3LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld3LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld3LanePost.data rfl w h hr

theorem ld3LanePost_clearTop (x : Forms.SimdStructure.Ld3LanePost.Fields) :
    (Forms.SimdStructure.Ld3LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld3LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3LanePost_schedule (x : Forms.SimdStructure.Ld3LanePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld3LanePost.encode x) =
    laneTargets 3 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld3LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld3LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld3LanePost.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld3LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld3LanePost.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld3LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld3LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld3LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld3LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3LanePost.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (ld3LanePost_schedule x)

theorem cycle_ld3LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld3LanePost split hword x obs

theorem ld3Replicate_encode_mask (x : Forms.SimdStructure.Ld3Replicate.Fields) :
    Forms.SimdStructure.Ld3Replicate.encode x &&& Forms.SimdStructure.Ld3Replicate.form.mask =
    Forms.SimdStructure.Ld3Replicate.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld3Replicate.data rfl x

theorem ld3Replicate_encode_inj :
    Function.Injective Forms.SimdStructure.Ld3Replicate.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld3Replicate.data rfl

theorem ld3Replicate_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld3Replicate.form.mask =
      Forms.SimdStructure.Ld3Replicate.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld3Replicate.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld3Replicate.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld3Replicate.data rfl w h hr

theorem ld3Replicate_clearTop (x : Forms.SimdStructure.Ld3Replicate.Fields) :
    (Forms.SimdStructure.Ld3Replicate.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld3Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3Replicate_schedule (x : Forms.SimdStructure.Ld3Replicate.Fields) :
    structureTargets (Forms.SimdStructure.Ld3Replicate.encode x) =
    laneTargets 3 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld3Replicate.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld3Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld3Replicate.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld3Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld3Replicate.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld3Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld3Replicate.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld3Replicate.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld3Replicate (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3Replicate.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (ld3Replicate_schedule x)

theorem cycle_ld3Replicate_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3Replicate.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld3Replicate split hword x obs

theorem ld3ReplicatePost_encode_mask (x : Forms.SimdStructure.Ld3ReplicatePost.Fields) :
    Forms.SimdStructure.Ld3ReplicatePost.encode x &&&
    Forms.SimdStructure.Ld3ReplicatePost.form.mask =
    Forms.SimdStructure.Ld3ReplicatePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld3ReplicatePost.data rfl x

theorem ld3ReplicatePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld3ReplicatePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld3ReplicatePost.data rfl

theorem ld3ReplicatePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld3ReplicatePost.form.mask =
      Forms.SimdStructure.Ld3ReplicatePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld3ReplicatePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld3ReplicatePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld3ReplicatePost.data rfl w h hr

theorem ld3ReplicatePost_clearTop (x : Forms.SimdStructure.Ld3ReplicatePost.Fields) :
    (Forms.SimdStructure.Ld3ReplicatePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld3ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld3ReplicatePost_schedule (x : Forms.SimdStructure.Ld3ReplicatePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld3ReplicatePost.encode x) =
    laneTargets 3 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld3ReplicatePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld3ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld3ReplicatePost.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld3ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld3ReplicatePost.encode x).getLsbD 21 = false := by
    simp only [Forms.SimdStructure.Ld3ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld3ReplicatePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld3ReplicatePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld3ReplicatePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3ReplicatePost.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 2) (ld3ReplicatePost_schedule x)

theorem cycle_ld3ReplicatePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld3ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld3ReplicatePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt)] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld3ReplicatePost split hword x obs

end IsaWitness.Release.Instruction.Lanes
