/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ExactFormExitEsb
public import IsaWitness.Std.Cycle.Proof.ProfileFaultForm
public import IsaWitness.Std.Forms.System.FeatureHints
public import IsaWitness.Std.Forms.System.FixedHints
public import IsaWitness.Std.Forms.System.Csdb
public import IsaWitness.Std.Forms.System.Hint
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Proof.ProfileOrderDefs
import all IsaWitness.Std.Cycle.Proof.ExactFormExitEsb
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Inventory.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Kit.RangedBtiStep
import all IsaWitness.Std.Forms.System.Core.Defs
import all IsaWitness.Std.Forms.System.FeatureHints.Defs
import all IsaWitness.Std.Forms.System.FixedHints.Defs
import all IsaWitness.Std.Forms.System.Csdb.Defs
import all IsaWitness.Std.Forms.System.Hint.Defs

/-!
# The seven `userSys` system forms: exact exit with the `ESB` run condition (burn-5, pipeline SysEsbScope)

CHKFEAT, CSDB, ESB, HINT, SEVL, WFE, WFI each issue one terminal hint call after the optional branch-target
check. `UserSysForm` collects what the exit needs. The census call condition allows `userSys`. There is no
direct exception entry. The cases are profile ordered, and their calls are never `DC ZVA`. `UserSysForm.exit`
gives `FormExitFP` through `exactFormExit_of_caseX` with `X = NoZva` and `censusErrorCallsNZ`, so no leaf stays open.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Every call of every path is not `DC ZVA`. -/
@[expose] def NZ (p : Prog) : Prop := ∀ G, p.CallArgs @NoZva G

namespace NZ

theorem done : NZ .done := fun _ => trivial
theorem raise {e : State → exception} : NZ (.raise e) := fun _ => trivial
theorem call {α : Type} {c : State → Call α} {k : α → Prog} (hc : ∀ s, NoZva s (c s)) (hk : ∀ v, NZ (k v)) :
    NZ (.call c k) := fun _ => ⟨fun s _ => hc s, fun v => hk v _⟩
theorem test {c : State → Bool} {a b : Prog} (ha : NZ a) (hb : NZ b) : NZ (.test c a b) :=
  fun _ => ⟨ha _, hb _⟩
theorem setRegs {g fp fr} {k : Prog} (h : NZ k) : NZ (.setRegs g fp fr k) := fun _ => h _
theorem bump {site : Nat} {k : Prog} (h : NZ k) : NZ (.bump site k) := fun _ => h _

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : NZ p) : NZ (BtiStep.decodePrefix see ks p) := by
  have hks : NZ (BtiStep.bumps ks p) := by
    induction ks with
    | nil => exact h
    | cons _ _ ih => exact bump ih
  exact setRegs hks

theorem eod (b : Bool) {p : Prog} (h : NZ p) : NZ (EodCases.eodW b p) := by
  cases b
  · exact h
  · exact test (call (fun _ => trivial) fun _ => h) h

theorem cases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ v, NZ (E.prog v)) : ∀ cs ∈ BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] v, NZ (cs.prog real v) := by
  intro cs hc R _ v
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h v)
  · exact decode see ks (test (call (fun _ => trivial) fun _ => h v) (h v))

theorem eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b v, NZ (D b v)) : ∀ cs ∈ EodCases.cases D see ks,
      ∀ (real : Type) [SailReal real] v, NZ (cs.prog real v) := by
  intro cs hc R _ v
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false v)
  · exact decode see ks (h true v)

end NZ

/-- What the exact exit needs from a `userSys` system form. -/
@[expose] def UserSysForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∉ [CallKind.sys, .sysInstr128, .timedWait, .callSupervisor, .checkSupervisorTrap]) ∧
  CallKind.takeException ∉ w.effects.calls ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x) ∧ NZ (cs.prog real x)

@[expose] def CheckedUserSys (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → UserSysForm w

theorem CheckedUserSys.nil : CheckedUserSys [] := fun _ h => nomatch h

theorem CheckedUserSys.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : UserSysForm w) (rest : CheckedUserSys fs) :
    CheckedUserSys (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- **Exact exit of a `userSys` system form**, with no open leaf. -/
theorem UserSysForm.exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : UserSysForm d.witness) : FormExitFP (cs.prog real d.fields) sX r := by
  have calls := d.witness.effects.calls_ok cs form.1 real d.fields
  have po := h.2.2 cs form.1 real d.fields
  exact (exactFormExit_of_caseX (X := @NoZva) H reach form args
    ⟨(formGapCtx H reach form).2, faultArg_of_calls h.2.1 calls _, po.2 _, po.1,
      censusErrorCallsNZ d H reach h.1⟩).fp

/-! ## The seven forms -/

private theorem hintCall (op : SystemHintOp) :
    ProfileOrder (.call (fun _ => (Call.userSys (.hint op) : Call Unit)) (fun _ => .done)) ∧
      NZ (.call (fun _ => (Call.userSys (.hint op) : Call Unit)) (fun _ => .done)) :=
  ⟨Or.inr ⟨fun _ => trivial, fun _ s => ⟨s, rfl⟩⟩, NZ.call (fun _ => trivial) fun _ => NZ.done⟩

private theorem callBody_cases (op : SystemHintOp) (see : Int) (ks : List Nat) :
    ∀ cs ∈ BtiStep.cases (Forms.System.callBody (fun (_ : Unit) => Call.userSys (.hint op))) see ks,
      ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x) ∧ NZ (cs.prog real x) :=
  fun cs hc real _ x => ⟨ProfileOrder.cases _ see ks (fun _ => (hintCall op).1) cs hc real x,
    NZ.cases _ see ks (fun _ => (hintCall op).2) cs hc real x⟩

private theorem feature_cases (f : Feature) (op : SystemHintOp) (see : Int) (ks : List Nat) :
    ∀ cs ∈ BtiStep.cases (Forms.System.FeatureHints.exec f (some op)) see ks,
      ∀ (real : Type) [SailReal real] x, ProfileOrder (cs.prog real x) ∧ NZ (cs.prog real x) :=
  fun cs hc real _ x =>
    ⟨ProfileOrder.cases _ see ks (fun _ => ProfileOrder.test (hintCall op).1 ProfileOrder.fail) cs hc real x,
     NZ.cases _ see ks (fun _ => NZ.test (hintCall op).2 NZ.raise) cs hc real x⟩

private theorem hint_body (b : Bool) (x : Forms.System.Hint.Fields) :
    ProfileOrder (Forms.System.Hint.body b x) ∧ NZ (Forms.System.Hint.body b x) := by
  unfold Forms.System.Hint.body
  split
  · exact ⟨ProfileOrder.eod b ProfileOrder.done, NZ.eod b NZ.done⟩
  · exact ⟨ProfileOrder.eod b (hintCall _).1, NZ.eod b (hintCall _).2⟩
  · exact ⟨ProfileOrder.test (ProfileOrder.eod b ProfileOrder.done) (ProfileOrder.eod b ProfileOrder.fail),
      NZ.test (NZ.eod b NZ.done) (NZ.eod b NZ.raise)⟩
  · exact ⟨ProfileOrder.fail, NZ.raise⟩
  · exact ⟨ProfileOrder.eod b ProfileOrder.fail, NZ.eod b NZ.raise⟩

private theorem userSysChkfeat : UserSysForm Forms.System.Chkfeat.witness :=
  ⟨by decide +kernel, by decide +kernel, feature_cases _ _ _ _⟩
private theorem userSysEsb : UserSysForm Forms.System.Esb.witness :=
  ⟨by decide +kernel, by decide +kernel, feature_cases _ _ _ _⟩
private theorem userSysCsdb : UserSysForm Forms.System.Csdb.witness :=
  ⟨by decide +kernel, by decide +kernel, callBody_cases _ _ _⟩
private theorem userSysSevl : UserSysForm Forms.System.Sevl.witness :=
  ⟨by decide +kernel, by decide +kernel, callBody_cases _ _ _⟩
private theorem userSysWfe : UserSysForm Forms.System.Wfe.witness :=
  ⟨by decide +kernel, by decide +kernel, callBody_cases _ _ _⟩
private theorem userSysWfi : UserSysForm Forms.System.Wfi.witness :=
  ⟨by decide +kernel, by decide +kernel, callBody_cases _ _ _⟩
private theorem userSysHint : UserSysForm Forms.System.Hint.witness :=
  ⟨by decide +kernel, by decide +kernel, fun cs hc real _ x =>
    ⟨ProfileOrder.eodCases _ _ _ (fun b v => (hint_body b v).1) cs hc real x,
     NZ.eodCases _ _ _ (fun b v => (hint_body b v).2) cs hc real x⟩⟩

/-- The seven `userSys` system forms (`SystemTable.systemUserSys`, modsys 4dfa8261865). -/
@[expose] noncomputable def formsSystemUserSys : List Form :=
  [Forms.System.Chkfeat.form, Forms.System.Csdb.form, Forms.System.Esb.form, Forms.System.Hint.form,
   Forms.System.Sevl.form, Forms.System.Wfe.form, Forms.System.Wfi.form]

theorem checkedSystemUserSys : CheckedUserSys formsSystemUserSys := by
  refine CheckedUserSys.cons Forms.System.Chkfeat.witness rfl userSysChkfeat ?_
  refine CheckedUserSys.cons Forms.System.Csdb.witness rfl userSysCsdb ?_
  refine CheckedUserSys.cons Forms.System.Esb.witness rfl userSysEsb ?_
  refine CheckedUserSys.cons Forms.System.Hint.witness rfl userSysHint ?_
  refine CheckedUserSys.cons Forms.System.Sevl.witness rfl userSysSevl ?_
  refine CheckedUserSys.cons Forms.System.Wfe.witness rfl userSysWfe ?_
  refine CheckedUserSys.cons Forms.System.Wfi.witness rfl userSysWfi ?_
  exact CheckedUserSys.nil

/-- **Exact exit of the seven `userSys` system forms.** -/
theorem systemUserSysExit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ formsSystemUserSys) : FormExitFP (cs.prog real d.fields) sX r :=
  UserSysForm.exit H reach form args (checkedSystemUserSys _ mem _ (H.invCanon _ _ d.inInv))

end
end IsaWitness.Std.Cycle.Proof
