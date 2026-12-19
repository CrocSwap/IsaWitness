/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCycle
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryWord
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureCycleLd1234` — TopLevel EC=0x24 bounds with `EntryHostPC` -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

variable {real : Type} [SailReal real] {inv : InventoryWitnesses} {s t : State}

/-- **StructureCycleOne**: LD1LanePost EC=0x24 preserves all user registers and `EntryHostPC`. -/
theorem entryStructure_ld1LanePost
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld1LanePost.Fields) (obs : cycleA64Word s = some (Ld1LanePost.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t :=
  ⟨cycle_ld1LanePost_ec24 h.1 hword v obs ec, h.2⟩

/-- **StructureCycleLd2**: LD2Lane EC=0x24 changes at most `Rt` and preserves `EntryHostPC`. -/
theorem entryStructure_ld2Lane
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld2Lane.Fields) (obs : cycleA64Word s = some (Ld2Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg v.rt] (projRegs s) (projRegs t) ∧ EntryHostPC s t :=
  ⟨cycle_ld2Lane_ec24 h.1 hword v obs ec, h.2⟩

/-- **StructureCycleThree**: LD3Lane EC=0x24 changes at most 2 targets and preserves
`EntryHostPC`. -/
theorem entryStructure_ld3Lane
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld3Lane.Fields) (obs : cycleA64Word s = some (Ld3Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt)] (projRegs s) (projRegs t) ∧
    EntryHostPC s t :=
  ⟨cycle_ld3Lane_ec24 h.1 hword v obs ec, h.2⟩

/-- **StructureCycleFour**: LD4Lane EC=0x24 changes at most 3 targets and preserves
`EntryHostPC`. -/
theorem entryStructure_ld4Lane
    (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (v : Ld4Lane.Fields) (obs : cycleA64Word s = some (Ld4Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [targetReg v.rt, nextVectorReg (targetReg v.rt),
      nextVectorReg (nextVectorReg (targetReg v.rt))] (projRegs s) (projRegs t) ∧
    EntryHostPC s t :=
  ⟨cycle_ld4Lane_ec24 h.1 hword v obs ec, h.2⟩

end IsaWitness.Cycle.Proof.User.Lanes
