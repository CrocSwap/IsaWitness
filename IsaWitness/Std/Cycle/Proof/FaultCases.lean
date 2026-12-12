/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DirectErrorCall
public import IsaWitness.Std.Cycle.Proof.SimpleErrorForm
import all IsaWitness.Std.Base.Schema.Defs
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

@[expose] def nonDirect (ks : List CallKind) : List CallKind :=
  ks.filter (fun k => k != .takeException)

-- CORE: dispatch the direct entry kind with its concrete arguments, preserving
-- the original call conditions for every other kind.
theorem errorCalls_direct {W : Footprint} {ks : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop} (others : ErrorCalls W (nonDirect ks) r @term)
    {α : Type} (a : Call α) (u : State) (hk : a.kind ∈ ks) (hi : ExecInvP W r u)
    (ha : ErrorCallQ u a ∧ FaultArg u a) :
    (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) := by
  by_cases d : a.kind = .takeException
  · cases a with
    | mem op => cases op <;> contradiction
    | sys op => cases op <;> contradiction
    | userSys op => cases op <;> contradiction
    | exc e =>
      cases e with
      | takeException el rec ret off =>
        exact ⟨fun _ => directErrorCall hi ha.1 ha.2, fun _ => directErrorCall hi ha.1 ha.2⟩
      | _ => contradiction
    | _ => contradiction
  exact others a u (List.mem_filter.mpr ⟨hk, by simpa using d⟩) hi ha.1

/-- The invariant is based at the original decode state even after a retry. -/
@[expose] def FaultCase (real : Type) [SailReal real] (x r : State) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields) : Prop :=
  ExecInvP (censusWritesFp d.witness) x r ∧
  (cs.prog real d.fields).CallArgs @FaultArg (fun _ => True) ∧
  (cs.prog real d.fields).ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @PartTakenTerm ∧
  ErrorCalls (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) x @PartTakenTerm

-- CORE: keep the census footprint based at the first decode for calls, then
-- use the preserved projection to identify the actual retry start.
theorem otherFormRegs_of_faultCases (H : S3HypBase inv s c acc)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      ErrorCase real r d cs ∨ FaultCase real sX r d cs) : OtherFormRegs real inv s := by
  intro sF sX drawn w r d cs reach form args u
  have selected := facts sF sX drawn w r d cs reach form
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ canon real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  by_cases retOk : ∃ v, (cs.prog real d.fields).run r = .ok () v
  · obtain ⟨_, eq⟩ := retOk
    simp [eq]
  have combined : ∃ (b : State) (Q : ∀ {α : Type}, State → Call α → Prop)
      (term : ∀ {α : Type}, Call α → Prop), ExecInvP W b r ∧
      (cs.prog real d.fields).CallArgs @Q (fun _ => True) ∧
      (cs.prog real d.fields).ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @term ∧
      (∀ {α : Type} (a : Call α) v, a.kind ∈ d.witness.effects.calls → ExecInvP W b v → Q v a →
        (¬ term a → RunOK2 (ExecInvP W b) (fun z => projRegs z = projRegs b) (TakenRegs b) ((a.run : SailM α) v)) ∧
        (term a → RunOK2 (fun _ => True) (fun z => projRegs z = projRegs b) (TakenRegs b) ((a.run : SailM α) v))) := by
    rcases selected with (ret | ⟨term, hq, callsOK⟩) | ⟨init, fa, hq, others⟩
    · obtain ⟨v, eq⟩ := ret r
      exact False.elim (retOk ⟨v, eq⟩)
    · exact ⟨r, @ErrorCallQ, @term, execInvP_of_form H reach form W, scope, hq, callsOK⟩
    · exact ⟨sX, (fun {_} v a => ErrorCallQ v a ∧ FaultArg v a), @PartTakenTerm, init,
        Prog.CallArgs.and scope fa, hq, fun a v => errorCalls_direct others a v⟩
  obtain ⟨base, Q, term, init, args', hq, callsOK⟩ := combined
  have eq := projRegs_of_execInvP init
  have result := prog_errorQuiet_sets (Is := ExecInvP W base) (Iw := fun v => projRegs v = projRegs base)
    (E := TakenRegs base) (R := Exception.Iesb.entryReadLocs ++ userLocs) (P := CensusSet W)
    (Term := @term) (Q := @Q)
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
    simpa only [eq, no, Bool.false_eq_true, ite_false] using result.2
  · intro he
    rw [he] at result
    simpa only [eq, TakenRegs, IsExceptionTaken, ite_true] using result.2

end
end IsaWitness.Std.Cycle.Proof

