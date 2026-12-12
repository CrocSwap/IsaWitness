/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ErrorQuietSets
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.Proof.S3CensusInventoryV2
public import IsaWitness.Std.Cycle.Proof.S3CensusSlowV2Proved
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
import all IsaWitness.Std.Cycle.Proof.S3FormInst
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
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

/-- Combine the executed call's structural scope and the inventory's argument facts. -/
@[expose] def ErrorCallQ {α : Type} (u : State) (a : Call α) : Prop :=
  LandScopeQ357S u a ∧ (NoDefectQ u a → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u a)

@[expose] def ErrorCalls (W : Footprint) (ks : List CallKind) (r : State)
    (term : ∀ {α : Type}, Call α → Prop) : Prop :=
  ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → ErrorCallQ u a →
    (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u))

/-- The inventory supplies the footprint for branch and data updates, allowed
raises, safe draws, and structural call facts. Only error ordering and primitive
receipts remain for forms capable of failing. -/
theorem otherFormRegs_of_census (H : S3HypBase inv s c acc)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      (cs.prog real d.fields).Returns ∨
      ∃ term : ∀ {α : Type}, Call α → Prop,
        (cs.prog real d.fields).ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @term ∧
        ErrorCalls (censusWritesFp d.witness) d.witness.effects.calls r @term) : OtherFormRegs real inv s := by
  intro sF sX drawn w r d cs reach form args u
  rcases facts sF sX drawn w r d cs reach form with ret | ⟨term, hq, callsOK⟩
  · obtain ⟨v, eq⟩ := ret r
    simp [eq]
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ canon real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have args' : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  have init := execInvP_of_form H reach form W
  have result := prog_errorQuiet_sets (Is := ExecInvP W r) (Iw := fun v => projRegs v = projRegs r)
    (E := TakenRegs r) (R := Exception.Iesb.entryReadLocs ++ userLocs) (P := CensusSet W)
    (Term := @term) (Q := @ErrorCallQ)
    (fun g fp hfp dis fr s hs =>
      ⟨execInvW_set_census W hd g fp hfp (fun l hl => dis l (List.mem_append_left _ hl)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
        (agree_of_disjointP (fr s) (fun l hl => dis l (List.mem_append_right _ hl)) s.regs k hk)⟩)
    (fun _ _ hr hm ht h => ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (fun a v hk hi ha => (callsOK a v hk hi ha).1)
    (fun a v hk hi ha => (callsOK a v hk hi ha).2)
    (fun e v hk hi => by
      have ready := hi.1.1.1.1
      have ha := raiseOK_allowed e v hk ready
      refine ⟨ha.1, ?_⟩
      split
      · exact fun _ => ⟨UserView.exec_to_end ready, projRegs_of_execInvP hi⟩
      · exact projRegs_of_execInvP hi)
    _ hq sets (d.witness.effects.calls_ok cs form.1 real d.fields) allowed safe _ args' r init trivial
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    rw [he] at result
    simpa only [no, Bool.false_eq_true, ite_false] using result.2
  · intro he
    rw [he] at result
    simpa only [TakenRegs, IsExceptionTaken, ite_true] using result.2

end
end IsaWitness.Std.Cycle.Proof

