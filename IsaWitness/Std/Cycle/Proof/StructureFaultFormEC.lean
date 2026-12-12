/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureFaultForm
public import IsaWitness.Std.Cycle.Proof.MultipleTransfersEC
public import IsaWitness.Std.Cycle.Proof.StructureOrderECDefs
public import IsaWitness.Std.Cycle.Proof.StructureWriteBounds
public import IsaWitness.Std.Cycle.Proof.AlignErrorCalls
public import IsaWitness.Std.Cycle.Proof.CensusWriteFp
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3ProjFrame
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.ProgTakenOnly
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {ts : List (Fin 32)}

theorem StructureExitEC.transport {p q : Prog} {x t z : State}
    (eq : p.run t = q.run z) (same : projRegs z = projRegs t) (h : StructureExitEC ts q x z) :
    StructureExitEC ts p x t := by
  rcases h with h | ⟨u,he,hf⟩
  · left
    intro u
    rw [eq]
    exact ⟨fun e err hk hw => ((h u).1 e err hk hw).trans same,
      fun err => (takenRegsFP_congr same).1 ((h u).2 err)⟩
  · exact Or.inr ⟨u, eq.trans he, same ▸ hf⟩

namespace StructureOrderEC

theorem access {p : Prog} (h : ∀ {W x}, AccessExit W x p) : StructureOrderEC ts p := by
  intro W x _ _ _ _ G ha t hg hi
  exact Or.inl (h G ha t hg hi)

theorem loop {p : Prog} (h : LaneRunEC ts p) : StructureOrderEC ts p := by
  intro W x ctx hw hd hs G ha t hg hi
  cases eq : p.run t with
  | ok =>
    left
    intro u
    rw [eq]
    simp
  | error e u =>
    obtain ⟨rfl, fault⟩ := h ctx hw hd hs G ha t hg hi.1 e u eq
    exact Or.inr ⟨u,eq,fault⟩

theorem closed (is : List (Fin 32)) : ControlClosed (StructureOrderEC is) where
  test {c a b} ha hb := by
    intro W x ctx hw hd hs G arg t hg hi
    cases hs with | test sa sb =>
      cases hc : c t
      · exact StructureExitEC.transport (q := b) (z := t) (by simp [hc]) rfl
          (hb ctx hw hd sb _ arg.2 t ⟨hg,t,rfl,hc⟩ hi)
      · exact StructureExitEC.transport (q := a) (z := t) (by simp [hc]) rfl
          (ha ctx hw hd sa _ arg.1 t ⟨hg,t,rfl,hc⟩ hi)
  bump {site p} h := by
    intro W x ctx hw hd hs G arg t hg hi
    cases hs with | bump sk =>
      exact StructureExitEC.transport (Prog.run_bump _ _ _) rfl
        (h ctx hw hd sk G arg (bumpState site t) hg ⟨execInvW_same (s := t) rfl rfl rfl hi.1,hi.2⟩)

theorem peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ a, StructureOrderEC ts (k a)) : StructureOrderEC ts (.peek f k) := by
  intro W x ctx hw hd hs G arg t hg hi
  cases hs with | peek sk =>
    exact StructureExitEC.transport (q := k (f t.regs)) (z := t) (by rw [Prog.run_peek]) rfl
      (h _ ctx hw hd (sk _) _ (arg _) t ⟨hg,rfl⟩ hi)

theorem skip {sites : Regs → List Nat} {p : Prog} (h : StructureOrderEC ts p) :
    StructureOrderEC ts (.skip sites p) := by
  intro W x ctx hw hd hs G arg t hg hi
  cases hs with | skip sk =>
    let z := skipState (sites t.regs) t
    have r : z.regs = t.regs := skipState_regs _ _
    have mt : z.mem = t.mem ∧ z.tags = t.tags := skipState_mem_tags _ _
    have hz : ExecInvP W x z := ⟨execInvW_same r mt.1 mt.2 hi.1, by rw [r]; exact hi.2⟩
    exact StructureExitEC.transport (q := p) (z := z) (by rw [Prog.run_skip])
      ((projRegs_of_execInvP hz).trans (projRegs_of_execInvP hi).symm)
      (h ctx hw hd sk G arg z (by rw [r]; exact hg) hz)

theorem choice {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} (safe : d.Safe)
    (h : ∀ a, StructureOrderEC ts (k a)) : StructureOrderEC ts (.choose site d k) := by
  intro W x ctx hw hd hs G arg t hg hi
  cases hs with | choose sk =>
    obtain ⟨v,hv⟩ := undef_pure d safe (nextLabel site t) (bumpState site t)
    exact StructureExitEC.transport (q := k v) (z := bumpState site t) (by rw [Prog.run_choose,hv]) rfl
      (h v ctx hw hd (sk v) G (arg v) _ hg ⟨execInvW_same (s := t) rfl rfl rfl hi.1,hi.2⟩)

theorem spFault {p : Prog} : StructureOrderEC ts (.call (fun _ => .exc .spAlignmentFault) fun _ => p) := by
  apply access
  intro W x
  exact AccessExit.callWith (fun _ _ hi => spAlignmentFault_projection hi)
    fun _ _ _ _ _ eq => (S3CallArgsAuto.dead_sp eq).elim

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ addr, StructureOrderEC ts (k addr)) : StructureOrderEC ts (baseProg rn k) := by
  unfold baseProg
  split
  · exact (closed _).bump (skip ((closed _).test spFault (peek h)))
  · exact peek h

theorem structureBase (sites : List Nat) (rn : BitVec 5) (tag : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, StructureOrderEC ts (k a b)) :
    StructureOrderEC ts (structureBaseProg sites true rn tag k) := by
  unfold structureBaseProg SimdAccess.checkAdvSimd
  refine SimdControlFacts.checkFpen (closed _) ?_ (fun el => access (AccessExit.fpTrap el))
    (access AccessExit.undefined)
  refine SimdControlFacts.checkStreaming (closed _) ?_ (access AccessExit.streaming)
  exact (closed _).bumps _ (choice (by intro _ _; exact ⟨_, rfl⟩)
    fun _ => skip (peek fun a => base rn (h a)))

theorem decode (see : Int) (ks : List Nat) {p : Prog} (h : StructureOrderEC ts p) :
    StructureOrderEC ts (BtiStep.decodePrefix see ks p) := by
  intro W x ctx hw hd hs G arg t hg hi
  cases hs with | setRegs sub sk =>
    let z := {t with regs := Register.SEE.set see t.regs}
    have hz : ExecInvP W x z :=
      ⟨execInvW_set_census W hd _ _ sub (by decide +kernel) (fun _ => BtiStep.see_frames see) t hi.1,
       fun l hl => LocAlg.agreeAt_trans (hi.2 l hl)
         (agree_of_disjointP (ls := userLocs) (BtiStep.see_frames see) (by decide +kernel) t.regs l hl)⟩
    exact StructureExitEC.transport (q := BtiStep.bumps ks p) (z := z) rfl
      ((projRegs_of_execInvP hz).trans (projRegs_of_execInvP hi).symm)
      ((closed _).bumps ks h ctx hw hd sk _ arg z ⟨t,hg,rfl⟩ hz)

theorem cases {F : Type} (E : BtiStep.ExecSpec F) (enc : F → BitVec 32) (see : Int) (ks : List Nat)
    (h : ∀ v, StructureOrderEC (structureTargets (enc v)) (E.prog v)) :
    ∀ cs ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] v,
      StructureOrderEC (structureTargets (enc v)) (cs.prog real v) := by
  intro cs hc R _ v
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h v)
  · exact decode see ks ((closed _).test (access (AccessExit.bteCall _)) (h v))

end StructureOrderEC

theorem CheckedStructureEC.nil : CheckedStructureEC [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedStructureEC.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : StructureFaultFormEC w) (rest : CheckedStructureEC fs) :
    CheckedStructureEC (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedStructureEC.append {fs gs : List Form} (a : CheckedStructureEC fs) (b : CheckedStructureEC gs) :
    CheckedStructureEC (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem StructureFaultFormEC.exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : StructureFaultFormEC d.witness) : StructureExitEC (structureTargets w) (cs.prog real d.fields) sX r := by
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have sets := cen.1.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  have henc : d.witness.spec.encode d.fields = w := by
    rcases form.2.2 with ⟨hc, _⟩ | ⟨_, _, _, _, _, _, _, _, hc, _⟩
    · exact s7_classify_sound inv w d hc
    · exact classifyAbove_sound inv _ w d hc
  obtain ⟨ctx,hi⟩ := formGapCtx H reach form
  obtain ⟨hw, hd⟩ := censusWriteFp d H.toS3HypBase
  rw [← henc]
  exact h cs form.1 real d.fields ctx hw hd sets _ scope r trivial hi

end
end IsaWitness.Std.Cycle.Proof
