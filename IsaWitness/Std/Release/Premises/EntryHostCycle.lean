/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.EntryCycle357S
public import IsaWitness.Std.Release.Premises.SvcNoRetry
public import IsaWitness.Std.Release.Premises.SvcFormEntryTagged
public import IsaWitness.Std.Cycle.Proof.S3WitnessedFull
public import IsaWitness.Std.Release.Premises.SvcDecoded
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiserCensus
public import IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
public import IsaWitness.Std.Cycle.Proof.S3CallNoSeeProof
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- At a host SVC receipt the saved PC identifies the following instruction.
No assumption on other decoded forms is needed. -/
theorem entryHostPC_of_cycle (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    : EntryHostPC s t := by
  intro host ec hw
  obtain ⟨_, _, _, _, back⟩ := svc_formEntry_tagged real start hw
    (svc_entry_of_cycle real start cfg wr hc nz hw)
  exact back host ec

/-- Generic entry does not require the host configuration. -/
theorem entryOffset_of_cycle (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → OtherFormRegs real inv s) : EntryOffset s t := by
  refine entryCycle357S real start cfg wr hc nz other ?_
  intro hw
  obtain ⟨k, hk, eq, syn, _⟩ := svc_formEntry_tagged real start hw
    (svc_entry_of_cycle real start cfg wr hc nz hw)
  exact ⟨k, hk, eq, syn⟩

theorem entryHostPC_full (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    : EntryHostPC s t :=
  entryHostPC_of_cycle real start cfg (witnessedRetry_full s c acc) hc nz

end
end IsaWitness.Std.Release

