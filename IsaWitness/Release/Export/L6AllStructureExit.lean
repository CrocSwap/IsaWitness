/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6OtherChecked
public import IsaWitness.Release.Export.L6SystemOtherExit

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false

open IsaWitness.Cycle.Proof.L6.L5A
open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

private theorem splitCase {op : Form} {p : Prog} (noSvc : Boundary.cycleSvcWord s = none)
    (ex : CaseExit s w op p x r) :
    L5C.FormExitFP p x r ∨
      (op ∈ formsStructureLoads ∧ ∃ u,
        p.run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (projRegs r) u ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) := by
  by_cases regular : L5C.FormExitFP p x r
  · exact .inl regular
  right
  apply Classical.byContradiction
  intro miss
  apply regular
  intro u
  refine ⟨(ex u).1, fun run nz => ?_⟩
  obtain ⟨ready,out⟩ := (ex u).2 run nz
  refine ⟨ready,?_⟩
  rcases out with eq | ⟨svc,_⟩ | ⟨_,trap,proj⟩ | ⟨_,load,ec,fault⟩
  · exact .inl eq
  · exact (svc noSvc).elim
  · exact .inr ⟨trap,proj⟩
  exact (miss ⟨load,u,run,fault,ec⟩).elim

theorem allCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    CaseExit s w d.form (cs.prog real d.fields) x r := by
  by_cases sys : d.form ∈ residualOther
  · exact systemOtherExit start cfg reach form sys
  exact structureOtherExit start reach form sys

/-- Across all decoded forms, the only extra outcome is an actual structure-load abort. -/
theorem allStructureExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (noSvc : Boundary.cycleSvcWord s = none)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs) :
    L5C.FormExitFP (cs.prog real d.fields) x r ∨
      (d.form ∈ formsStructureLoads ∧ ∃ u,
        (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (projRegs r) u ∧
        ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) :=
  splitCase noSvc (allCase start cfg reach form)

end IsaWitness.Release.L6.L5A
