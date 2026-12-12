/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.BranchOrderDefs
public import IsaWitness.Std.Cycle.Proof.S3ProfileWeak
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace BranchTail

theorem done : BranchTail .done := by
  intro W x t _ _
  exact ⟨t, rfl⟩

theorem write {g fp fr} {k : Prog} (h : BranchTail k) :
    BranchTail (.setRegs g fp fr k) := by
  intro W x t hs hw
  cases hs with
  | setRegs hc hk =>
    rw [Prog.run_setRegs]
    exact h hk (execW_set_census g fp hc.2 fr t hw)

theorem bump {site : Nat} {k : Prog} (h : BranchTail k) : BranchTail (.bump site k) := by
  intro W x t hs hw
  cases hs with
  | bump hk =>
    rw [Prog.run_bump]
    exact h hk (execW_same (s := t) rfl rfl rfl hw)

theorem skip {sites : Regs → List Nat} {k : Prog} (h : BranchTail k) : BranchTail (.skip sites k) := by
  intro W x t hs hw
  cases hs with
  | skip hk =>
    rw [Prog.run_skip]
    have go (ls : List Nat) (u : State) (hu : ExecW x u) : ExecW x (skipState ls u) := by
      induction ls generalizing u with
      | nil => exact hu
      | cons i _ ih => exact ih (bumpState i u) (execW_same (s := u) rfl rfl rfl hu)
    exact h hk (go _ t hw)

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ a, BranchTail (k a)) :
    BranchTail (.peek f k) := by
  intro W x t hs hw
  cases hs with
  | peek hk =>
    rw [Prog.run_peek]
    exact h _ (hk _) hw

theorem test {c : State → Bool} {a b : Prog} (ha : BranchTail a) (hb : BranchTail b) :
    BranchTail (.test c a b) := by
  intro W x t hs hw
  cases hs with
  | test h1 h2 =>
    rw [Prog.run_test]
    split
    · exact ha h1 hw
    · exact hb h2 hw

theorem profile (op : ProfOp) {k : Unit → Prog} (h : BranchTail (k ())) :
    BranchTail (.call (fun _ => .profile op) k) := by
  intro W x t hs hw
  cases hs with
  | call hk =>
    obtain ⟨u, hr, _⟩ := Debug.Off.profileOff t op hw.1.1.off hw.1.1.user
    change (Call.profile op).run t = .ok () u at hr
    have ok := profile_runOK_weak (W := W) hw op
    rw [hr] at ok
    rw [Prog.run_call, hr]
    exact h (hk ()) (show ExecW x u from ok)

end BranchTail

namespace BranchOrder

theorem tail {p : Prog} (h : BranchTail p) : BranchOrder p := by
  intro W x ks _ _ _ hs
  apply AccessExit.of_all
  intro t hi u
  obtain ⟨z,hz⟩ := h hs hi.1.1.1
  rw [hz]
  simp

theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (nt : ∀ t, ¬ PartTakenTerm (c t)) (h : ∀ a, BranchOrder (k a)) :
    BranchOrder (.call c k) := by
  intro W x ks hd he hc hs
  cases hc with | call hm hk =>
    cases hs with | call sk =>
      exact AccessExit.callNext (fun t q hi => (he _ _ (hm t) hi q).1 (nt t))
        fun v => h v hd he (hk v) (sk v)

theorem quietWrite {g fp fr} {k : Prog}
    (dis : ∀ r ∈ Exception.Iesb.entryReadLocs ++ userLocs, ∀ l ∈ fp, LocAlg.overlap r l = false)
    (h : BranchOrder k) : BranchOrder (.setRegs g fp fr k) := by
  intro W x ks hd he hc hs
  cases hc with | setRegs hk =>
    cases hs with | setRegs sub sk =>
      intro G hG t hg hi u
      let z := {t with regs := g t t.regs}
      have hz : ExecInvP W x z :=
        ⟨execInvW_set_census W hd g fp sub (fun r hr => dis r (List.mem_append_left _ hr)) fr t hi.1,
         fun r hr => LocAlg.agreeAt_trans (hi.2 r hr)
          (agree_of_disjointP (ls := userLocs) (fr t)
            (fun r hr => dis r (List.mem_append_right _ hr)) t.regs r hr)⟩
      have eq := (projRegs_of_execInvP hz).trans (projRegs_of_execInvP hi).symm
      obtain ⟨bad,taken⟩ := h hd he hk sk _ hG z ⟨t,hg,rfl⟩ hz u
      exact ⟨fun e hh h1 h2 => (bad e hh h1 h2).trans eq,
        fun hh => (takenRegsFP_congr eq).1 (taken hh)⟩

theorem bump {site : Nat} {k : Prog} (h : BranchOrder k) :
    BranchOrder (.bump site k) := by
  intro W x ks hd he hc hs
  cases hc with | bump ck =>
    cases hs with | bump sk =>
      exact AccessExit.closed.bump (h hd he ck sk)

theorem skip {sites : Regs → List Nat} {k : Prog} (h : BranchOrder k) :
    BranchOrder (.skip sites k) := by
  intro W x ks hd he hc hs
  cases hc with | skip ck =>
    cases hs with | skip sk =>
      exact AccessExit.skipSites (h hd he ck sk)

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ a, BranchOrder (k a)) :
    BranchOrder (.peek f k) := by
  intro W x ks hd he hc hs
  cases hc with | peek ck =>
    cases hs with | peek sk =>
      exact AccessExit.peekAt fun _ => h _ hd he (ck _) (sk _)

theorem choice {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (safe : u.Safe) (h : ∀ a, BranchOrder (k a)) :
    BranchOrder (.choose site u k) := by
  intro W x ks hd he hc hs
  cases hc with | choose ck =>
    cases hs with | choose sk =>
      exact AccessExit.choice safe fun v => h v hd he (ck v) (sk v)

theorem test {c : State → Bool} {a b : Prog} (ha : BranchOrder a) (hb : BranchOrder b) :
    BranchOrder (.test c a b) := by
  intro W x ks hd he hc hs
  cases hc with | test ck cl =>
    cases hs with | test sk sl =>
      exact AccessExit.closed.test (ha hd he ck sk) (hb hd he cl sl)

theorem fail : BranchOrder (.raise fun _ => .Error_Undefined ()) :=
  by intro W x ks _ _ _ _; exact AccessExit.undefined

theorem stop : BranchOrder (.raise fun _ => .Error_ExceptionTaken ()) := by
  intro W x ks _ _ _ _
  intro G _ t _ hi u
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  rw [Prog.run_raise]
  refine ⟨fun _ eq => ?_, fun eq => ?_⟩
  · cases eq; exact fun _ _ => rfl
  · cases eq; exact fun ne => (ne hw.1.1.user.el0).elim

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : BranchOrder p) :
    BranchOrder (BtiStep.decodePrefix see ks p) := by
  have hks : BranchOrder (BtiStep.bumps ks p) := by
    induction ks with
    | nil => exact h
    | cons _ _ ih => exact bump ih
  exact quietWrite see_disjoint_projection hks

theorem eod (b : Bool) {p : Prog} (h : BranchOrder p) : BranchOrder (EodCases.eodW b p) := by
  cases b
  · exact h
  · exact test (call (fun _ h => h) fun _ => h) h

theorem eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b v, BranchOrder (D b v)) : ∀ cs ∈ EodCases.cases D see ks,
      ∀ (real : Type) [SailReal real] v, BranchOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false v)
  · exact decode see ks (h true v)


theorem cases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ v, BranchOrder (E.prog v)) : ∀ cs ∈ BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] v, BranchOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h v)
  · exact decode see ks (test (call (fun _ h => h) fun _ => h v) (h v))

end BranchOrder

theorem CheckedBranch.nil : CheckedBranch [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedBranch.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : BranchFaultForm w) (rest : CheckedBranch fs) :
    CheckedBranch (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedBranch.append {fs gs : List Form} (a : CheckedBranch fs) (b : CheckedBranch gs) :
    CheckedBranch (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem BranchFaultForm.exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : BranchFaultForm d.witness) : FormExitFP (cs.prog real d.fields) sX r := by
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have sets := cen.1.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  have calls := d.witness.effects.calls_ok cs form.1 real d.fields
  have he : ErrorCalls (censusWritesFp d.witness) d.witness.effects.calls sX @PartTakenTerm := by
    refine censusErrorCalls d H reach @PartTakenTerm (fun _ hm => hm) ?_
    intro k hk bad
    rcases List.mem_cons.mp bad with rfl | hbad
    · exact h.2.1 hk
    · exact h.1 k hk hbad
  exact h.2.2 cs form.1 real d.fields cen.1.2.2.2.1 he calls sets _ scope r trivial
    (formGapCtx H reach form).2

end
end IsaWitness.Std.Cycle.Proof
