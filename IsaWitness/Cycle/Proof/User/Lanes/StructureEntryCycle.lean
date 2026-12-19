/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.NoLaneChange24
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryOne
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryLd2
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryThree
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryFour

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntryCycle` — EC=0x24 dispatch combinators (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

/-- At an EC=0x24 abort from `EntryOffsetFP ∨ StructureEntry`, LD1LanePost preserves all regs. -/
theorem cycle_ld1LanePost_ec24 (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1LanePost.Fields) (obs : cycleA64Word s = some (Ld1LanePost.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s := by
  rcases h with exactExit | split
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact split.ld1LanePost hword v obs

/-- At an EC=0x24 abort from `EntryOffsetFP ∨ StructureEntry`, LD2Lane changes at most `Rt`. -/
theorem cycle_ld2Lane_ec24 (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2Lane.Fields) (obs : cycleA64Word s = some (Ld2Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg v.rt] (projRegs s) (projRegs t) := by
  rcases h with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact split.ld2Lane hword v obs

/-- At an EC=0x24 abort from `EntryOffsetFP ∨ StructureEntry`, LD3Lane changes at most 2 regs. -/
theorem cycle_ld3Lane_ec24 (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3Lane.Fields) (obs : cycleA64Word s = some (Ld3Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt)] (projRegs s) (projRegs t) := by
  rcases h with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact split.ld3Lane hword v obs

/-- At an EC=0x24 abort from `EntryOffsetFP ∨ StructureEntry`, LD4Lane changes at most 3 regs. -/
theorem cycle_ld4Lane_ec24 (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4Lane.Fields) (obs : cycleA64Word s = some (Ld4Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt),
      nextVectorReg (nextVectorReg (targetReg v.rt))] (projRegs s) (projRegs t) := by
  rcases h with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · exact split.ld4Lane hword v obs

end IsaWitness.Cycle.Proof.User.Lanes
