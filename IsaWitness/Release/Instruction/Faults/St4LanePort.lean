/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `St4LanePort` — real `Forms.SimdStructure.St4Lane*` ports (D1124) -/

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

theorem st4Lane_encode_mask (x : Forms.SimdStructure.St4Lane.Fields) :
    Forms.SimdStructure.St4Lane.encode x &&& Forms.SimdStructure.St4Lane.form.mask =
    Forms.SimdStructure.St4Lane.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St4Lane.data rfl x

theorem st4Lane_encode_inj :
    Function.Injective Forms.SimdStructure.St4Lane.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St4Lane.data rfl

theorem st4Lane_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.St4Lane.form.mask =
      Forms.SimdStructure.St4Lane.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.St4Lane.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.St4Lane.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.St4Lane.data rfl w h hr

theorem st4Lane_clearTop (x : Forms.SimdStructure.St4Lane.Fields) :
    (Forms.SimdStructure.St4Lane.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4Lane_loadBit (x : Forms.SimdStructure.St4Lane.Fields) :
    (Forms.SimdStructure.St4Lane.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4Lane_schedule (x : Forms.SimdStructure.St4Lane.Fields) :
    structureTargets (Forms.SimdStructure.St4Lane.encode x) =
    laneTargets 4 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.St4Lane.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.St4Lane.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.St4Lane.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.St4Lane.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.St4Lane.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte]

theorem structureEntry_st4Lane (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4Lane.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (st4Lane_schedule x)

theorem cycle_st4Lane_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4Lane.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4Lane.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_st4Lane split hword x obs

theorem st4LanePost_encode_mask (x : Forms.SimdStructure.St4LanePost.Fields) :
    Forms.SimdStructure.St4LanePost.encode x &&& Forms.SimdStructure.St4LanePost.form.mask =
    Forms.SimdStructure.St4LanePost.form.value :=
  IsaWitness.Forms.Export.encode_mask _ Forms.SimdStructure.St4LanePost.data rfl x

theorem st4LanePost_encode_inj :
    Function.Injective Forms.SimdStructure.St4LanePost.encode :=
  IsaWitness.Forms.Export.encode_inj _ Forms.SimdStructure.St4LanePost.data rfl

theorem st4LanePost_encode_onto (w : BitVec 32)
    (h : w &&& Forms.SimdStructure.St4LanePost.form.mask =
      Forms.SimdStructure.St4LanePost.form.value)
    (hr : ∀ c ∈ Forms.SimdStructure.St4LanePost.form.reserved, w &&& c.1 ≠ c.2) :
    ∃ x, Forms.SimdStructure.St4LanePost.encode x = w :=
  IsaWitness.Forms.Export.encode_onto _ Forms.SimdStructure.St4LanePost.data rfl w h hr

theorem st4LanePost_clearTop (x : Forms.SimdStructure.St4LanePost.Fields) :
    (Forms.SimdStructure.St4LanePost.encode x).getLsbD 31 = false := by
  simp only [Forms.SimdStructure.St4LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4LanePost_loadBit (x : Forms.SimdStructure.St4LanePost.Fields) :
    (Forms.SimdStructure.St4LanePost.encode x).getLsbD 22 = false := by
  simp only [Forms.SimdStructure.St4LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

theorem st4LanePost_schedule (x : Forms.SimdStructure.St4LanePost.Fields) :
    structureTargets (Forms.SimdStructure.St4LanePost.encode x) =
    laneTargets 4 (targetReg x.rt) := by
  have h24 : (Forms.SimdStructure.St4LanePost.encode x).getLsbD 24 = true := by
    simp only [Forms.SimdStructure.St4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h13 : (Forms.SimdStructure.St4LanePost.encode x).getLsbD 13 = true := by
    simp only [Forms.SimdStructure.St4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have h21 : (Forms.SimdStructure.St4LanePost.encode x).getLsbD 21 = true := by
    simp only [Forms.SimdStructure.St4LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  have hrt :
      (Forms.SimdStructure.St4LanePost.encode x).extractLsb' 0 5 = x.rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.SimdStructure.St4LanePost.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [structureTargets, h24, h13, h21, hrt, ↓reduceIte]

theorem structureEntry_st4LanePost (h : StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4LanePost.encode x)) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) :=
  h.prefixTargets hword obs (n := 3) (st4LanePost_schedule x)

theorem cycle_st4LanePost_ec24_form
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (x : Forms.SimdStructure.St4LanePost.Fields)
    (obs : cycleA64Word s = some (Forms.SimdStructure.St4LanePost.encode x))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg x.rt, nextVectorReg (targetReg x.rt),
      nextVectorReg (nextVectorReg (targetReg x.rt))] (projRegs s) (projRegs t) ∧
      EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact structureEntry_st4LanePost split hword x obs

end IsaWitness.Release.Instruction.Faults
