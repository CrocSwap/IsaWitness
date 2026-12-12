/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureCycleAssembly
import all IsaWitness.Std.Cycle.Proof.SystemTable
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Open family 1 of 2 (wholecycle.tsv: systemSys-dispatch, 6 forms): the dispatch
error paths of every reached primitive system operation (MRS, MSR reg/imm, SYS,
SYSL, SYSP) keep the projected registers, or end in a taken exception. -/
@[expose] def SysDispatchResidual (real : Type) [SailReal real] (s : State) : Prop :=
  ∀ f x dr w r, ∀ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w → ExecForm real fullInventory w x r d cs → d.form ∈ systemSys →
    SystemDispatchErrors (censusWritesFp d.witness) x

/-- DRAFT whole-cycle wrapper (option a). Only the signed premises
`L1CycleStartPremises357S` and `CfgScope`, plus the open systemSys family as a named
hypothesis. Open family 2 (structure loads with a lane fault, 20 forms) is not a
hypothesis: LaneSplitTdccCycle.scopedCycleTraceSat refutes `EntryOffsetFP` there under
the signed premises, so it shows up as the `StructureEntry` disjunct, which pins the
change to the decoded structure targets (LaneFault). -/
theorem wholeCycleV2 (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (sysDispatch : SysDispatchResidual real s) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t := by
  obtain ⟨h | ⟨_, f, x, dr, w, r, d, cs, reach, form, _, _, op, bad⟩, pc⟩ :=
    entryStructure_dispatch real start cfg hc nz
  · exact ⟨h, pc⟩
  · exact absurd (sysDispatch f x dr w r d cs reach form op) bad

end
end IsaWitness.Std.Cycle.Proof
