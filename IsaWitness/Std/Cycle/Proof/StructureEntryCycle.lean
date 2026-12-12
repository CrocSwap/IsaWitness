/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ExactFormExit
public import IsaWitness.Std.Cycle.Proof.TakenRegsFP
public import IsaWitness.Std.Release.Premises.EntryHostCycle
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.StructureEntryWord
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.StructureEntryCase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Only system cases remain as an input. It suffices to cover the actual
decoded case with its call arguments, and only on a non-SVC cycle. -/
@[expose] def ResidualExitFP (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w → ExecForm real inv w x r d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    d.form ∈ residualOther → FormExitFP (cs.prog real d.fields) x r

-- CORE: separate actual system exits from structure aborts after eliminating retry and SVC paths.
theorem entryStructure_of_cycle (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → ResidualExitFP real inv s) :
    EntryOffsetFP s t ∨ StructureEntry real inv s t := by
  by_cases hw : Boundary.cycleSvcWord s = none
  · have finish : ProjEndFP s t → EntryOffsetFP s t ∨ StructureEntry real inv s t := by
      rintro (eq | fp)
      · exact .inl (.inl ⟨0#64, .inl rfl, by simp [eq], by intro bad; contradiction⟩)
      · exact .inl (.inr ⟨hw, fp⟩)
    have H := start.toS3Hyp
    rcases entry_exec_cases real start cfg wr hc nz with h | h | h
    · exact finish (.inl h.2)
    · exact finish (.inl (noTargetRetry_projection H.toS3HypBase h nz))
    obtain ⟨f,x,dr,w,r,u,d,cs,reach,form,err⟩ := h
    have args := start.runScope357S real f x r dr w d cs reach form
    by_cases sys : d.form ∈ residualOther
    · have before := projRegs_of_execForm H.toS3HypBase reach form
      obtain ⟨undef,taken⟩ := other hw f x dr w r d cs reach form args sys u
      rcases err with ⟨e, he, hk, ready, _, eq⟩ | ⟨he, hel, hend⟩
      · exact finish (.inl (eq.trans ((undef e he hk ready).trans before)))
      · obtain ⟨ready, post⟩ := taken he hel
        exact finish ((projEndFP_congr before).mp (projEndFP_syncEnd post hend ready hel))
    exact (entryStructure_of_form H hw reach form args sys err).elim finish Or.inr
  · exact .inl (.inl (entryOffset_of_cycle real start cfg wr hc nz (fun h => (hw h).elim)))

theorem entryStructure_full (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → ResidualExitFP real fullInventory s) :
    (EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∧ EntryHostPC s t :=
  ⟨entryStructure_of_cycle real start cfg (witnessedRetry_full s c acc) hc nz other,
    entryHostPC_full real start cfg hc nz⟩

end
end IsaWitness.Std.Cycle.Proof

