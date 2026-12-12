/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.RaiseProjection
public import IsaWitness.Std.Cycle.Proof.OtherCycleRegs
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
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

/-- A retry may have changed SEE. Restart the footprint at the actual form
start, so it need not include SEE merely to account for the preceding attempt. -/
theorem execInvP_of_form (H : S3HypBase inv s c acc) {sF sX r : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (W : Footprint) : ExecInvP W r r := by
  have hi := (reachExec_execInv_base H reach).1
  apply execInvP_start
  refine ⟨?_, Exception.restore_self _ _⟩
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, cl, hc, ctx, he, hs, _⟩
  · exact hi
  · have hw := (S3SeeRetryFinal.seeRetryInv_of_link H.invCanon
      (fun f wf h => S3PartTakenCensusV2.drawsSafe_fullInventory_free f wf (H.invCanon _ _ h))
      cl hc ctx he hs hi).1.1
    exact execInv_start r hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1

/-- What a taken primitive must deliver for an observable exception. -/
@[expose] def TakenRegs (r u : State) : Prop :=
  u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r

/-- Per-form sufficient conditions. The initial invariant, safe draws and
argument scope come from the cycle and inventory. -/
@[expose] def FormErrorFacts (r : State) (p : Prog) : Prop :=
  ∃ (W : Footprint) (ws : List Loc) (ks : List CallKind) (rs : List RaiseKind)
    (term : ∀ {α : Type}, Call α → Prop),
    W.Pairwise Exception.Disj ∧ (∀ l ∈ ws, l ∈ W) ∧ (∀ l ∈ ws, l ∈ s3DataLocs) ∧
    (∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → projRegs u = projRegs r →
      LandScopeQ357S u a → ¬ term a →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → projRegs u = projRegs r →
      LandScopeQ357S u a → term a →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (∀ e : exception, RaiseKind.of e ∈ rs → AllowedExc e ∧ IsExceptionTaken e = false) ∧
    p.ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @term ∧ p.Writes ws ∧ p.Calls ks ∧ p.Raises rs

theorem otherFormRegs_of_facts (H : S3HypBase inv s c acc)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      FormErrorFacts r (cs.prog real d.fields)) : OtherFormRegs real inv s := by
  intro sF sX drawn w r d cs reach form args u
  obtain ⟨W, ws, ks, rs, term, hd, hw, hws, call, last, hr, quiet, hwrites, hcalls, hraises⟩ :=
    facts sF sX drawn w r d cs reach form
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ (H.invCanon _ _ d.inInv) real cs form.1 d.fields
  have init := execInvP_of_form H reach form W
  have err := @error_projection (TakenRegs r) ws ks rs @LandScopeQ357S @term r W hd hw hws
    call last hr _ quiet hwrites hcalls hraises safe args r u init
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    simpa only [no, Bool.false_eq_true, ite_false] using err he
  · intro he
    simpa only [TakenRegs, IsExceptionTaken, ite_true] using err he

end
end IsaWitness.Std.Cycle.Proof

