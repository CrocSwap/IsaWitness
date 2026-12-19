/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Lanes.Ld2LanePort
public import IsaWitness.Release.Instruction.Lanes.Ld3LanePort
public import IsaWitness.Release.Instruction.Lanes.Ld4LanePort

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `LaneSplitClassPort` — D393 GB10 LD2/LD3/LD4 split witnesses (D1120) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Release.Instruction.Lanes
set_option autoImplicit false

/-- D393 GB10 `LD2 {v0.d, v1.d}[0], [x1]` fields. -/
def ld2SplitFields : Forms.SimdStructure.Ld2Lane.Fields :=
  { q := 0#1, scale := 2#2, s := 0#1, size := 1#2, rn := 1#5, rt := 0#5 }

/-- D393 GB10 `LD2 {v0.d, v1.d}[0], [x1]` instruction word. -/
def ld2SplitWord : BitVec 32 := Forms.SimdStructure.Ld2Lane.encode ld2SplitFields

theorem ld2Split_operands :
    Forms.SimdStructure.Ld2Lane.operands ld2SplitFields =
      some (.lane .double ⟨0, by decide⟩) := rfl

theorem ld2SplitWord_classify :
    classifyForm ld2SplitWord = some Forms.SimdStructure.Ld2Lane.form := by
  decide +kernel

theorem ld2SplitWord_clearTop : ld2SplitWord.getLsbD 31 = false :=
  ld2Lane_clearTop ld2SplitFields

theorem ld2SplitWord_schedule : structureTargets ld2SplitWord = [0, 1] := by
  simpa [ld2SplitWord, ld2SplitFields, targetReg, laneTargets, nextVectorReg] using
    ld2Lane_schedule ld2SplitFields

theorem ld2SplitWord_entry_bound {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (obs : cycleA64Word s = some ld2SplitWord)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [0] (projRegs s) (projRegs t) ∧ EntryHostPC s t :=
  cycle_ld2Lane_ec24_form h hword ld2SplitFields obs ec

/-- D393 GB10 `LD3 {v0.d, v1.d, v2.d}[0], [x1]` fields (`LaneTriple` target). -/
def ld3SplitFields : Forms.SimdStructure.Ld3Lane.Fields :=
  { q := 0#1, scale := 2#2, s := 0#1, size := 1#2, rn := 1#5, rt := 0#5 }

/-- D393 GB10 `LD3 {v0.d, v1.d, v2.d}[0], [x1]` instruction word. -/
def ld3SplitWord : BitVec 32 := Forms.SimdStructure.Ld3Lane.encode ld3SplitFields

theorem ld3Split_operands :
    Forms.SimdStructure.Ld3Lane.operands ld3SplitFields =
      some (.lane .double ⟨0, by decide⟩) := rfl

theorem ld3SplitWord_classify :
    classifyForm ld3SplitWord = some Forms.SimdStructure.Ld3Lane.form := by
  decide +kernel

theorem ld3SplitWord_clearTop : ld3SplitWord.getLsbD 31 = false :=
  ld3Lane_clearTop ld3SplitFields

theorem ld3SplitWord_schedule : structureTargets ld3SplitWord = [0, 1, 2] := by
  simpa [ld3SplitWord, ld3SplitFields, targetReg, laneTargets, nextVectorReg] using
    ld3Lane_schedule ld3SplitFields

theorem ld3SplitWord_entry_bound {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (obs : cycleA64Word s = some ld3SplitWord)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [0, 1] (projRegs s) (projRegs t) ∧ EntryHostPC s t :=
  cycle_ld3Lane_ec24_form h hword ld3SplitFields obs ec

/-- D393 GB10 `LD4 {v0.d, v1.d, v2.d, v3.d}[0], [x1]` fields. -/
def ld4SplitFields : Forms.SimdStructure.Ld4Lane.Fields :=
  { q := 0#1, scale := 2#2, s := 0#1, size := 1#2, rn := 1#5, rt := 0#5 }

/-- D393 GB10 `LD4 {v0.d, v1.d, v2.d, v3.d}[0], [x1]` instruction word. -/
def ld4SplitWord : BitVec 32 := Forms.SimdStructure.Ld4Lane.encode ld4SplitFields

theorem ld4Split_operands :
    Forms.SimdStructure.Ld4Lane.operands ld4SplitFields =
      some (.lane .double ⟨0, by decide⟩) := rfl

theorem ld4SplitWord_classify :
    classifyForm ld4SplitWord = some Forms.SimdStructure.Ld4Lane.form := by
  decide +kernel

theorem ld4SplitWord_clearTop : ld4SplitWord.getLsbD 31 = false :=
  ld4Lane_clearTop ld4SplitFields

theorem ld4SplitWord_schedule : structureTargets ld4SplitWord = [0, 1, 2, 3] := by
  simpa [ld4SplitWord, ld4SplitFields, targetReg, laneTargets, nextVectorReg] using
    ld4Lane_schedule ld4SplitFields

theorem ld4SplitWord_entry_bound {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (obs : cycleA64Word s = some ld4SplitWord)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [0, 1, 2] (projRegs s) (projRegs t) ∧ EntryHostPC s t :=
  cycle_ld4Lane_ec24_form h hword ld4SplitFields obs ec

end IsaWitness.Release.Instruction.Lanes
