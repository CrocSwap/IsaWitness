/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureCycleAssembly
public import IsaWitness.Std.Cycle.Proof.StructureEntryLd2
public import IsaWitness.Std.Cycle.Proof.NoLaneChange24
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem entryStructure_clearTop (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    {w : BitVec 32} (obs : cycleA64Word s = some w) (clear : w.getLsbD 31 = false) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t := by
  obtain ⟨exit, pc⟩ := entryStructure_dispatch real start cfg hc nz
  refine ⟨exit.resolve_right ?_, pc⟩
  rintro ⟨_, _, _, _, w', _, _, _, _, _, same, bit, _⟩
  cases Option.some.inj (same.symm.trans obs)
  exact Bool.noConfusion (bit.symm.trans clear)

/-- At a data abort from LD2, only the first vector destination can have
changed. The bound is for the original and final states of TopLevel. -/
theorem entryStructure_ld2 (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (v : Ld2Lane.Fields) (obs : cycleA64Word s = some (Ld2Lane.encode v))
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneAgree [target v.rt] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  have clear : (Ld2Lane.encode v).getLsbD 31 = false := by
    simp only [Ld2Lane.encode, BitVec.getLsbD_append]
    simp (config := {decide := true})
  obtain ⟨exit, pc⟩ := entryStructure_clearTop real start cfg hc nz obs clear
  refine ⟨?_, pc⟩
  rcases exit with exactExit | split
  · rw [exactExit.exact24 ec]
    exact ⟨rfl, fun _ _ => rfl⟩
  · exact split.ld2Lane start.toS3Hyp v obs

end
end IsaWitness.Std.Cycle.Proof
