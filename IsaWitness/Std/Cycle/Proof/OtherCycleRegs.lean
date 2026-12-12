/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

/-- The actual start of either a direct or a retried form has the cycle's projection. -/
theorem projRegs_of_execForm {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypBase inv s c acc) (reach : ReachExec s sF sX drawn w)
    (form : ExecForm real inv w sX sExec d cs) : projRegs sExec = projRegs s := by
  have pre := projRegs_of_reachExec H reach
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, _, hc, _, he, hs, _⟩
  · exact pre
  · exact (seeRaised_projection H (d := d0) hc he hs).1.trans pre

/-- Local obligations at an executing form. The two error kinds need different
endpoints because the undefined handler itself performs exception entry. -/
@[expose] def OtherFormRegs (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ sF sX drawn w sExec (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
    ∀ u, (∀ e, (cs.prog real d.fields).run sExec = .error (.User e) u →
        (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW sX u → projRegs u = projRegs sExec) ∧
      ((cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) u →
        u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs sExec)

/-- Interrupts, fetch faults, retry tails, handlers and epilogues require no
additional register hypothesis beyond the two local form obligations. -/
theorem otherCycle_regs (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (localRegs : OtherFormRegs real inv s) : projRegs t = projRegs s := by
  have H := start.toS3Hyp.toS3HypBase
  rcases entry_exec_cases real start cfg wr hc nz with h | h | h
  · exact h.2
  · exact noTargetRetry_projection H h nz
  obtain ⟨f, x, dr, w, r, u, d, cs, reach, form, err⟩ := h
  have before := projRegs_of_execForm H reach form
  obtain ⟨undef, taken⟩ := localRegs f x dr w r d cs reach form
    (start.runScope357S real f x r dr w d cs reach form) u
  rcases err with ⟨e, he, hk, ready, _, eq⟩ | ⟨he, hel, hend⟩
  · exact eq.trans ((undef e he hk ready).trans before)
  · obtain ⟨ready, eq⟩ := taken he hel
    exact (projRegs_of_syncEnd hend ready hel).trans (eq.trans before)

end
end IsaWitness.Std.Cycle.Proof

