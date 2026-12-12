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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Only a taken FP exception may advance the cumulative status flags.
The undefined handler still requires exact agreement at the raise. -/
@[expose] def FormExitFP (p : Prog) (x r : State) : Prop :=
  ∀ u, (∀ e, p.run r = .error (.User e) u →
      (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW x u → projRegs u = projRegs r) ∧
    (p.run r = .error (.User (.Error_ExceptionTaken ())) u → TakenRegsFP r u)

theorem ExactFormExit.fp {p : Prog} {x r : State} (h : ExactFormExit p x r) : FormExitFP p x r :=
  fun u => ⟨(h u).1, fun he => takenRegsFP_of_takenRegs ((h u).2 he)⟩

@[expose] def OtherFormRegsFP (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    FormExitFP (cs.prog real d.fields) sX r

@[expose] def EntryOffsetFP (s t : State) : Prop :=
  EntryOffset s t ∨ (Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t))

-- CORE: error paths before the form and the undefined handler preserve exact
-- registers. Only a taken form can use the FP branch of the projection.
theorem otherCycle_regsFP (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (localRegs : OtherFormRegsFP real inv s) : ProjEndFP s t := by
  have H := start.toS3Hyp.toS3HypBase
  rcases entry_exec_cases real start cfg wr hc nz with h | h | h
  · exact .inl h.2
  · exact .inl (noTargetRetry_projection H h nz)
  obtain ⟨f, x, dr, w, r, u, d, cs, reach, form, err⟩ := h
  have before := projRegs_of_execForm H reach form
  obtain ⟨undef, taken⟩ := localRegs f x dr w r d cs reach form
    (start.runScope357S real f x r dr w d cs reach form) u
  rcases err with ⟨e, he, hk, ready, _, eq⟩ | ⟨he, hel, hend⟩
  · exact .inl (eq.trans ((undef e he hk ready).trans before))
  · obtain ⟨ready, post⟩ := taken he hel
    exact (projEndFP_congr before).mp (projEndFP_syncEnd post hend ready hel)

-- CORE: SVC uses the exact tagged proof. For every other word the PC correction
-- is zero, and the exception syndrome governs the only possible FPSR change.
theorem entryOffsetFP_of_cycle (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → OtherFormRegsFP real inv s) : EntryOffsetFP s t := by
  by_cases hw : Boundary.cycleSvcWord s = none
  · rcases otherCycle_regsFP real start cfg wr hc nz (other hw) with eq | fp
    · exact .inl ⟨0#64, .inl rfl, by simp [eq], by intro bad; contradiction⟩
    · exact .inr ⟨hw, fp⟩
  · exact .inl (entryOffset_of_cycle real start cfg wr hc nz (fun h => (hw h).elim))

theorem EntryOffsetFP.exact_of_not_fp (h : EntryOffsetFP s t) (no : ¬ fpTrapExit t) :
    EntryOffset s t :=
  h.elim id (fun f => (no f.2.1).elim)

theorem entryOffsetFP_full (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (other : Boundary.cycleSvcWord s = none → OtherFormRegsFP real fullInventory s) :
    EntryOffsetFP s t ∧ EntryHostPC s t :=
  ⟨entryOffsetFP_of_cycle real start cfg (witnessedRetry_full s c acc) hc nz other,
    entryHostPC_full real start cfg hc nz⟩

end
end IsaWitness.Std.Cycle.Proof

