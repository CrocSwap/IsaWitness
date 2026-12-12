/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

theorem svc_no_retry (start : L1CycleStartPremises357S inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) : ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, u, _, _, reach, cl, hc, _, hrun, see, _⟩
  have H := start.toS3Hyp
  have a64 : s.regs.PSTATE.nRW = 0#1 := (userReadyCycle_to_stepReady H.ready H.hnoReset).user.aarch64
  have svc := svcWord_of_reachExec a64 H.hnoReset hw reach
  obtain ⟨hf, he⟩ := decoded_svc start.word.invCanon svc cl
  clear cl
  obtain ⟨f, W, hi, x⟩ := d
  dsimp only at hf he cs hc hrun
  subst hf
  obtain rfl := eq_of_heq he
  have noSee := (S3SeeRaiserCensus.noSee_fullInventory _ _ fullInventory_svc (by decide) real cs hc x).run
    (CallNoSee.primNoSee_of CallNoSee.modelCallsNoSee)
    (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ fullInventory_svc real cs hc x) hrun
  rw [noSee] at see
  cases see

theorem svc_entry_of_cycle (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (hw : Boundary.cycleSvcWord s ≠ none) : FormEntry real inv s t := by
  rcases entry_exec_cases real start cfg wr hc nz with h | h | h
  · exact (hw h.1).elim
  · exact (svc_no_retry start hw h).elim
  · exact h

end
end IsaWitness.Std.Release

