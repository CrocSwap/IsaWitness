/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureCycleLd2
public import IsaWitness.Std.Cycle.Proof.StructureEntryOne
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs

/-! # D393 StructureCycleOne: a data abort from LD1 (lane, post-index) leaves TopLevel's projection exact

At a data abort (EC 0x24) from Ld1LanePost, the user projection of TopLevel's final state equals the original
(`entryStructure_ld1`, via `entryStructure_clearTop` and `StructureEntry.ld1LanePost`). -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **StructureCycleOne.** -/
theorem entryStructure_ld1 (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (v : Ld1LanePost.Fields) (obs : cycleA64Word s = some (Ld1LanePost.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t := by
  have clear : (Ld1LanePost.encode v).getLsbD 31 = false := by
    simp only [Ld1LanePost.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  obtain ⟨exit, pc⟩ := entryStructure_clearTop real start cfg hc nz obs clear
  refine ⟨?_, pc⟩
  rcases exit with exactExit | split
  · exact exactExit.exact24 ec
  · exact split.ld1LanePost start.toS3Hyp v obs

end
end IsaWitness.Std.Cycle.Proof
