/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `Ld4LanePort` — real `Forms.SimdStructure.Ld4*` ports (D1120) -/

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

theorem ld4Lane_encode_mask (x : Forms.SimdStructure.Ld4Lane.Fields) :
    Forms.SimdStructure.Ld4Lane.encode x &&& Forms.SimdStructure.Ld4Lane.form.mask =
    Forms.SimdStructure.Ld4Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld4Lane.data rfl x

theorem ld4Lane_encode_inj :
    Function.Injective Forms.SimdStructure.Ld4Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld4Lane.data rfl

theorem ld4Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld4Lane.form.mask =
      Forms.SimdStructure.Ld4Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld4Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld4Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld4Lane.data rfl w h hr

theorem ld4Lane_clearTop (x : Forms.SimdStructure.Ld4Lane.Fields) :
    (Forms.SimdStructure.Ld4Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld4Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4Lane_schedule (x : Forms.SimdStructure.Ld4Lane.Fields) :
    structureTargets (Forms.SimdStructure.Ld4Lane.encode x) =
    laneTargets 4 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld4Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld4Lane.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld4Lane.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld4Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld4Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld4Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4Lane.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (ld4Lane_schedule x)

theorem cycle_ld4Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld4Lane split hword x obs

theorem ld4LanePost_encode_mask (x : Forms.SimdStructure.Ld4LanePost.Fields) :
    Forms.SimdStructure.Ld4LanePost.encode x &&& Forms.SimdStructure.Ld4LanePost.form.mask =
    Forms.SimdStructure.Ld4LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld4LanePost.data rfl x

theorem ld4LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld4LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld4LanePost.data rfl

theorem ld4LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld4LanePost.form.mask =
      Forms.SimdStructure.Ld4LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld4LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld4LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld4LanePost.data rfl w h hr

theorem ld4LanePost_clearTop (x : Forms.SimdStructure.Ld4LanePost.Fields) :
    (Forms.SimdStructure.Ld4LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld4LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4LanePost_schedule (x : Forms.SimdStructure.Ld4LanePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld4LanePost.encode x) =
    laneTargets 4 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld4LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld4LanePost.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld4LanePost.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld4LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld4LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld4LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4LanePost.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (ld4LanePost_schedule x)

theorem cycle_ld4LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld4LanePost split hword x obs

theorem ld4Replicate_encode_mask (x : Forms.SimdStructure.Ld4Replicate.Fields) :
    Forms.SimdStructure.Ld4Replicate.encode x &&& Forms.SimdStructure.Ld4Replicate.form.mask =
    Forms.SimdStructure.Ld4Replicate.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld4Replicate.data rfl x

theorem ld4Replicate_encode_inj :
    Function.Injective Forms.SimdStructure.Ld4Replicate.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld4Replicate.data rfl

theorem ld4Replicate_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld4Replicate.form.mask =
      Forms.SimdStructure.Ld4Replicate.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld4Replicate.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld4Replicate.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld4Replicate.data rfl w h hr

theorem ld4Replicate_clearTop (x : Forms.SimdStructure.Ld4Replicate.Fields) :
    (Forms.SimdStructure.Ld4Replicate.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld4Replicate.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4Replicate_schedule (x : Forms.SimdStructure.Ld4Replicate.Fields) :
    structureTargets (Forms.SimdStructure.Ld4Replicate.encode x) =
    laneTargets 4 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld4Replicate.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld4Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld4Replicate.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld4Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld4Replicate.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld4Replicate.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld4Replicate.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld4Replicate.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld4Replicate (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4Replicate.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (ld4Replicate_schedule x)

theorem cycle_ld4Replicate_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4Replicate.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4Replicate.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld4Replicate split hword x obs

theorem ld4ReplicatePost_encode_mask (x : Forms.SimdStructure.Ld4ReplicatePost.Fields) :
    Forms.SimdStructure.Ld4ReplicatePost.encode x &&&
    Forms.SimdStructure.Ld4ReplicatePost.form.mask =
    Forms.SimdStructure.Ld4ReplicatePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.Ld4ReplicatePost.data rfl x

theorem ld4ReplicatePost_encode_inj :
    Function.Injective Forms.SimdStructure.Ld4ReplicatePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.Ld4ReplicatePost.data rfl

theorem ld4ReplicatePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.Ld4ReplicatePost.form.mask =
      Forms.SimdStructure.Ld4ReplicatePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.Ld4ReplicatePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.Ld4ReplicatePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.Ld4ReplicatePost.data rfl w h hr

theorem ld4ReplicatePost_clearTop (x : Forms.SimdStructure.Ld4ReplicatePost.Fields) :
    (Forms.SimdStructure.Ld4ReplicatePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.Ld4ReplicatePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem ld4ReplicatePost_schedule (x : Forms.SimdStructure.Ld4ReplicatePost.Fields) :
    structureTargets (Forms.SimdStructure.Ld4ReplicatePost.encode x) =
    laneTargets 4 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.Ld4ReplicatePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.Ld4ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.Ld4ReplicatePost.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.Ld4ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.Ld4ReplicatePost.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.Ld4ReplicatePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.Ld4ReplicatePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.Ld4ReplicatePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte, Bool.false_eq_true]

theorem structureEntry_ld4ReplicatePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4ReplicatePost.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (ld4ReplicatePost_schedule x)

theorem cycle_ld4ReplicatePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.Ld4ReplicatePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.Ld4ReplicatePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_ld4ReplicatePost split hword x obs

end IsaWitness.Release.Instruction.Lanes
