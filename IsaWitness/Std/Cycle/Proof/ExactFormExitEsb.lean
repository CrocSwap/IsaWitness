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
public import IsaWitness.Std.Cycle.Proof.ExactFormExit
import all IsaWitness.Std.Cycle.Proof.S3EsbScope
import all IsaWitness.Std.Cycle.Proof.FaultCases
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
public import IsaWitness.Std.Cycle.Proof.EsbErrorCallsR
public import IsaWitness.Std.Cycle.Proof.CensusErrorCalls

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release

/-!
# Exact form exit with the `ESB` run condition (burn-5, pipeline SysEsbScope)

`ErrorCallsX X` is `ErrorCalls` restricted to calls that satisfy the run condition `EsbRunR W r u a` and `X`, and
`FaultCaseX X` is `FaultCase` with `ErrorCallsX X` and `X` along the program. `exactFormExit_of_caseX` adds
`esbRunR_callArgs` to the walk's call condition inside the proof, so its conclusion is the unchanged
`ExactFormExit`. `censusErrorCallsNZ` gives the census call obligations for forms with `userSys` calls but no
`DC ZVA` (`X = NoZva`), with no open leaf; `censusErrorCallsZva` keeps `DC ZVA` as the Gap 11 leaf `zva`.
-/

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Calls other than `DC ZVA`. A program whose calls all satisfy this never reaches the Gap 11 leaf. -/
@[expose] def NoZva : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.dcZva _) => False
  | _, _, _ => True

/-- `ErrorCalls` for calls that also satisfy the `ESB` run condition and an extra call condition `X`. -/
@[expose] def ErrorCallsX (X : ∀ {α : Type}, State → Call α → Prop) (W : Footprint) (ks : List CallKind)
    (r : State) (term : ∀ {α : Type}, Call α → Prop) : Prop :=
  ∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → ErrorCallQ u a → EsbRunR W r u a → X u a →
    (¬ term a → RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (term a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u))

theorem ErrorCalls.toX {X : ∀ {α : Type}, State → Call α → Prop} {W : Footprint} {ks : List CallKind} {r : State}
    {term : ∀ {α : Type}, Call α → Prop} (h : ErrorCalls W ks r @term) : ErrorCallsX @X W ks r @term :=
  fun a u hk hi hq _ _ => h a u hk hi hq

/-- `FaultCase` with the run-conditioned call obligations, for programs whose calls satisfy `X`. -/
@[expose] def FaultCaseX (X : ∀ {α : Type}, State → Call α → Prop) (real : Type) [SailReal real] (x r : State)
    (d : DecodedForm inv) (cs : Case d.witness.spec.Fields) : Prop :=
  ExecInvP (censusWritesFp d.witness) x r ∧
  (cs.prog real d.fields).CallArgs @FaultArg (fun _ => True) ∧
  (cs.prog real d.fields).CallArgs @X (fun _ => True) ∧
  (cs.prog real d.fields).ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @PartTakenTerm ∧
  ErrorCallsX @X (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) x @PartTakenTerm

omit [SailReal.Laws real] in
theorem FaultCase.toX {x r : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (h : FaultCase real x r d cs) : FaultCaseX (fun _ _ => True) real x r d cs :=
  ⟨h.1, h.2.1, callArgs_of_forall (fun _ _ => trivial) _, h.2.2.1, ErrorCalls.toX (X := fun _ _ => True) h.2.2.2⟩

theorem errorCalls_directX {X : ∀ {α : Type}, State → Call α → Prop} {W : Footprint} {ks : List CallKind}
    {r : State} {term : ∀ {α : Type}, Call α → Prop} (others : ErrorCallsX @X W (nonDirect ks) r @term)
    {α : Type} (a : Call α) (u : State) (hk : a.kind ∈ ks) (hi : ExecInvP W r u)
    (ha : ((ErrorCallQ u a ∧ FaultArg u a) ∧ X u a) ∧ EsbRunR W r u a) :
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
        exact ⟨fun _ => directErrorCall hi ha.1.1.1 ha.1.1.2, fun _ => directErrorCall hi ha.1.1.1 ha.1.1.2⟩
      | _ => contradiction
    | _ => contradiction
  exact others a u (List.mem_filter.mpr ⟨hk, by simpa using d⟩) hi ha.1.1.1 ha.2 ha.1.2

/-- **Exact form exit, run-conditioned fault case.** The conclusion is the unchanged `ExactFormExit`. -/
theorem exactFormExit_of_caseX {X : ∀ {α : Type}, State → Call α → Prop} (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (selected : FaultCaseX @X real sX r d cs) :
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
  have esb : (cs.prog real d.fields).CallArgs (EsbRunR W sX) (fun _ => True) := esbRunR_callArgs H reach form
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  by_cases retOk : ∃ v, (cs.prog real d.fields).run r = .ok () v
  · obtain ⟨_, eq⟩ := retOk
    simp [eq]
  obtain ⟨init, fa, hx, hq, others⟩ := selected
  have args' := Prog.CallArgs.and (Prog.CallArgs.and (Prog.CallArgs.and scope fa) hx) esb
  have eq := projRegs_of_execInvP init
  have result := prog_errorQuiet_sets (Is := ExecInvP W sX) (Iw := fun v => projRegs v = projRegs sX)
    (E := TakenRegs sX) (R := Exception.Iesb.entryReadLocs ++ userLocs) (P := CensusSet W)
    (Term := @PartTakenTerm) (Q := fun {_} v a => ((ErrorCallQ v a ∧ FaultArg v a) ∧ X v a) ∧ EsbRunR W sX v a)
    (fun g fp hfp dis fr s hs =>
      ⟨execInvW_set_census W hd g fp hfp (fun l hl => dis l (List.mem_append_left _ hl)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
        (agree_of_disjointP (fr s) (fun l hl => dis l (List.mem_append_right _ hl)) s.regs k hk)⟩)
    (fun _ _ hr hm ht h => ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (fun a v hk hi ha => (errorCalls_directX others a v hk hi ha).1)
    (fun a v hk hi ha => (errorCalls_directX others a v hk hi ha).2)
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

/-- One `userSys` call other than `DC ZVA`, under the run condition: no Gap 11 leaf. -/
theorem userSysErrorCallNZ {W : Footprint} {r : State}
    (hNmi : featureAt r.regs .FEAT_NMI = false) (hRas : featureAt r.regs .FEAT_RAS = true)
    {α : Type} (a : Call α) (u : State) (hk : a.kind ∈ [CallKind.userSys]) (hi : ExecInvP W r u)
    (hq : ErrorCallQ u a) (hR : EsbRunR W r u a) (hz : NoZva u a) :
    (¬ PartTakenTerm a →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) ∧
    (PartTakenTerm a →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r) ((a.run : SailM α) u)) := by
  cases a with
  | userSys op =>
    cases op with
    | read reg t =>
      exact ⟨fun h => absurd trivial h, fun _ => userSysRead_errorOK reg t hi⟩
    | write reg t =>
      have hw : reg.writable = true := hq.scope
      exact ⟨fun h => absurd trivial h, fun _ => userSysWrite_errorOK_of_writable reg t hw hi⟩
    | keyed row t =>
      exact ⟨fun h => absurd trivial h, fun _ => userSysKeyed_errorOK row t hi⟩
    | msrImm op1 crm op2 field operand =>
      exact ⟨fun h => absurd trivial h, fun _ => msrImm_errorOK op1 crm op2 field operand hi hq⟩
    | hint h =>
      refine ⟨fun hn => absurd trivial hn, fun _ => hint_errorOK_esb h hi hq fun e => ?_⟩
      subst e
      rcases hR with hn | ⟨hF, hA⟩
      · exact (hn : False).elim
      · exact hintEsb_errorOK hi hF hA hNmi hRas
    | dcZva t => exact (hz : False).elim
    | timedWait tw => simp [Call.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

/-- The `ESB` run condition's feature facts at the decode state, from the cycle-start interrupt configuration. -/
theorem nmiRas_of_reach {s sF r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF r drawn w) :
    featureAt r.regs .FEAT_NMI = false ∧ featureAt r.regs .FEAT_RAS = true := by
  have hFI := featureImpl_reachExec H.toS3HypBase reach
  have hFeat : ∀ f, featureAt r.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hFI]
  exact ⟨(hFeat _).trans H.intCfg.2.1, (hFeat _).trans H.intCfg.2.2.2⟩

private theorem out_single {d : DecodedForm inv} {α : Type} {a : Call α}
    (out : ∀ k ∈ d.witness.effects.calls, k ∉ [CallKind.sys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap])
    (hk : a.kind ∈ nonDirect d.witness.effects.calls) (hu : ¬ a.kind = .userSys) :
    (∀ k ∈ [a.kind], k ∈ d.witness.effects.calls) ∧
    ∀ k ∈ [a.kind], k ∉ [CallKind.takeException, .sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap] := by
  obtain ⟨mem, ne⟩ := nonDirect_subset _ hk
  refine ⟨fun k hk' => by rw [List.mem_singleton.mp hk']; exact mem, fun k hk' hit => ?_⟩
  rw [List.mem_singleton.mp hk'] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h | h | h | h | h | h
  · exact ne h
  · exact out _ mem (by simp [h])
  · exact hu h
  all_goals exact out _ mem (by simp [h])

/-- **Census call obligations for forms whose programs issue no `DC ZVA`.** Each `userSys` call goes to
`userSysErrorCallNZ`, which takes its `ESB` facts from the run condition. Every other non-direct kind goes to
`censusErrorCalls`. There are no open leaves. -/
theorem censusErrorCallsNZ {s sF r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (d : DecodedForm inv) (H : S3Hyp inv s c acc) (reach : ReachExec s sF r drawn w)
    (out : ∀ k ∈ d.witness.effects.calls, k ∉ [CallKind.sys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap]) :
    ErrorCallsX @NoZva (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) r @PartTakenTerm := by
  intro α a u hk hi hq hR hz
  obtain ⟨hNmi, hRas⟩ := nmiRas_of_reach H reach
  by_cases hu : a.kind = .userSys
  · exact userSysErrorCallNZ hNmi hRas a u (by rw [hu]; exact List.mem_singleton_self _) hi hq hR hz
  · obtain ⟨sub, o⟩ := out_single out hk hu
    exact censusErrorCalls (ks := [a.kind]) d H reach @PartTakenTerm sub o a u (List.mem_singleton_self _) hi hq

/-- **Census call obligations with the Gap 11 leaf.** As `censusErrorCallsNZ`, for programs that may issue
`DC ZVA`; `zva` is the pending Gap 11 leaf. -/
theorem censusErrorCallsZva {s sF r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (d : DecodedForm inv) (H : S3Hyp inv s c acc) (reach : ReachExec s sF r drawn w)
    (out : ∀ k ∈ d.witness.effects.calls, k ∉ [CallKind.sys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap])
    (zva : ∀ (t : BitVec 5) u, ExecInvP (censusWritesFp d.witness) r u → ErrorCallQ u (.userSys (.dcZva t)) →
      RunOK2 (ExecInvP (censusWritesFp d.witness) r) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((Call.userSys (.dcZva t)).run u)) :
    ErrorCallsX (fun _ _ => True) (censusWritesFp d.witness) (nonDirect d.witness.effects.calls) r @PartTakenTerm := by
  intro α a u hk hi hq hR _
  obtain ⟨hNmi, hRas⟩ := nmiRas_of_reach H reach
  by_cases hu : a.kind = .userSys
  · exact userSysErrorCallR hNmi hRas zva a u (by rw [hu]; exact List.mem_singleton_self _) hi hq hR
  · obtain ⟨sub, o⟩ := out_single out hk hu
    exact censusErrorCalls (ks := [a.kind]) d H reach @PartTakenTerm sub o a u (List.mem_singleton_self _) hi hq

end
end IsaWitness.Std.Cycle.Proof
