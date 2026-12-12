/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureCycleLd2
public import IsaWitness.Std.Cycle.Proof.StructureEntryFour
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs

/-! # D393 StructureCycleFour: the TopLevel bound for a data abort from Ld4Lane

At a data abort (EC 0x24) from Ld4Lane, only the first three vector destinations can have changed between the original and final states of TopLevel
(`entryStructure_ld4`, via `entryStructure_clearTop` and `StructureEntry.ld4Lane`). -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **StructureCycleFour.** -/
theorem entryStructure_ld4 (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (v : Ld4Lane.Fields) (obs : cycleA64Word s = some (Ld4Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [target v.rt, nextVectorReg (target v.rt), nextVectorReg (nextVectorReg (target v.rt))] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  have clear : (Ld4Lane.encode v).getLsbD 31 = false := by
    simp only [Ld4Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  obtain ⟨exit, pc⟩ := entryStructure_clearTop real start cfg hc nz obs clear
  refine ⟨?_, pc⟩
  rcases exit with exactExit | split
  · rw [exactExit.exact24 ec]
    exact ⟨rfl, fun _ _ => rfl⟩
  · exact split.ld4Lane start.toS3Hyp v obs

end
end IsaWitness.Std.Cycle.Proof
