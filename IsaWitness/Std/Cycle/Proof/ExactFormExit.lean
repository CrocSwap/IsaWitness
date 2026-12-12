/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCases
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
public import IsaWitness.Std.Cycle.Proof.CheckedVectorLogic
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

/-- Exact preservation for one execution, usable independently of other forms. -/
@[expose] def ExactFormExit (p : Prog) (sX r : State) : Prop :=
    ∀ u, (∀ e, p.run r = .error (.User e) u →
        (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW sX u → projRegs u = projRegs r) ∧
      (p.run r = .error (.User (.Error_ExceptionTaken ())) u →
        u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r)

-- CORE: isolate the exact branch of the census so relaxed FP exits can coexist with it.
theorem exactFormExit_of_case (H : S3HypBase inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (selected : ErrorCase real r d cs ∨ FaultCase real sX r d cs) :
    ExactFormExit (cs.prog real d.fields) sX r := by
  intro u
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

-- CORE: split only on membership in the proved inventory families.
theorem exactFormExit_of_checked (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (checked : d.form ∈ integerForms ++ formsVectorLogic) :
    ExactFormExit (cs.prog real d.fields) sX r := by
  apply exactFormExit_of_case H.toS3HypBase reach form args
  have canon := H.invCanon _ _ d.inInv
  rcases List.mem_append.mp checked with left | right
  · exact .inl ((checkedIntegerForms _ left _ canon).at_case (d := d) H.toS3HypBase form.1)
  · exact .inr ((checkedVectorLogic _ right _ canon).at_case H reach form)

end
end IsaWitness.Std.Cycle.Proof

