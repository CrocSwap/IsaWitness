/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.CensusFaultForm
public import IsaWitness.Std.Cycle.Proof.BranchFaultArg
public import IsaWitness.Std.Arch.LoadStore.PairDecode
public import IsaWitness.Std.Arch.LoadStore.PairNA
import all IsaWitness.Std.Arch.LoadStore.Pair.Defs
import all IsaWitness.Std.Arch.LoadStore.PairNA.Defs
import all IsaWitness.Std.Arch.LoadStore.PairDecode.Defs
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.Writeback.Defs
import all IsaWitness.Std.Kit.LoadStore.WbDecode.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.ErrorOrder
import all IsaWitness.Std.Cycle.Proof.DirectErrorCall

import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
open IsaWitness.Std.Forms.LoadStore
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace FaultOrder

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, FaultOrder (k v)) :
    FaultOrder (.peek f k) := ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩

theorem skip {ks : Regs → List Nat} {k : Prog} (h : FaultOrder k) : FaultOrder (.skip ks k) :=
  ⟨h.1, fun _ => h.2 _⟩

theorem eod (b : Bool) {p : Prog} (h : FaultOrder p) : FaultOrder (EodCases.eodW b p) := by
  cases b
  · exact h
  · exact closed.test (call (fun _ h => h) (fun _ => trivial) fun _ => h) h

theorem eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b v, FaultOrder (D b v)) : ∀ cs ∈ EodCases.cases D see ks,
      ∀ (real : Type) [SailReal real] v, FaultOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false v)
  · exact decode see ks (h true v)

theorem accGpr (op : MemOp) (nt priv tc : Bool) {k : AccessDescriptor → Prog}
    (h : ∀ a, FaultOrder (k a)) : FaultOrder (accGPRProg op nt priv tc k) :=
  choice fun _ => skip (peek h)

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, FaultOrder (k a)) :
    FaultOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact closed.bump (skip (closed.test (call (fun _ h => h) (fun _ => trivial)
      (fun _ => peek h)) (peek h)))
  · exact peek h

theorem storeData (sz : Nat) (rt : BitVec 5) (unknown : Bool) {k : BitVec sz → Prog}
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (storeDataProg sz rt unknown k) := by
  cases unknown
  · exact peek h
  · exact choice fun _ => h _

theorem bigEndian {k : Bool → Prog} (h : ∀ b, FaultOrder (k b)) : FaultOrder (bigEndProg k) :=
  closed.bump (skip (closed.bump (peek h)))

theorem afterWrite {g fp fr} {k : Prog} (h : k.Calls [] ∧ k.Raises []) :
    FaultOrder (.setRegs g fp fr k) :=
  ⟨Or.inr h, fun _ => faultArg_of_calls (by simp) h.1 _⟩

theorem speQuiet : speTail.Calls [] ∧ speTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

theorem wbQuiet (rn : BitVec 5) (wb unk : Bool) (a : BitVec 64) :
    (wbTail rn wb unk a).Calls [] ∧ (wbTail rn wb unk a).Raises [] := by
  have sb (v : BitVec 64) : (setBase rn v speTail).Calls [] ∧ (setBase rn v speTail).Raises [] := by
    unfold setBase
    split <;> exact ⟨.setRegs speQuiet.1, .setRegs speQuiet.2⟩
  cases wb
  · exact speQuiet
  cases unk
  · exact sb a
  · exact ⟨.choose fun _ => (sb _).1, .choose fun _ => (sb _).2⟩

theorem spe : FaultOrder speTail := closed.test write done

theorem wbEnd (rn : BitVec 5) (wb unk : Bool) (a : BitVec 64) :
    FaultOrder (wbTail rn wb unk a) := by
  have sb (v : BitVec 64) : FaultOrder (setBase rn v speTail) := by
    unfold setBase
    split <;> exact afterWrite speQuiet
  cases wb
  · exact spe
  cases unk
  · exact sb a
  · exact choice fun _ => sb _

theorem pairEnd (sz : Nat) (sg unk : Bool) (t u : BitVec 5) (d e : BitVec sz)
    {k : Prog} (h : k.Calls [] ∧ k.Raises []) : FaultOrder (setPair sz sg unk t u d e k) := by
  have both (a b : BitVec 64) : FaultOrder (setX t a (setX u b k)) :=
    afterWrite ⟨.setRegs h.1, .setRegs h.2⟩
  cases unk
  · exact both _ _
  · exact choice fun _ => choice fun _ => both _ _

theorem loadOverlap (b ov : Bool) {k : Bool → Prog} (h : ∀ v, FaultOrder (k v)) :
    FaultOrder (ldpOverlap b ov k) := by
  unfold ldpOverlap
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h true)
  · exact eod b (h false)

theorem pairOverlap (b ov ld wb : Bool) {k : Bool → Bool → Bool → Prog}
    (h : ∀ u v w, FaultOrder (k u v w)) : FaultOrder (pairOverlapLD b ov ld wb k) := by
  unfold pairOverlapLD
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · exact loadOverlap b ld fun u => h u true wb
    · exact loadOverlap b ld fun u => h u false false
  · exact loadOverlap b ld fun u => h u false wb

theorem storeOverlap (b ov : Bool) {k : Bool → Prog} (h : ∀ u, FaultOrder (k u)) :
    FaultOrder (wbOverlapST b ov k) := by
  unfold wbOverlapST
  split
  · apply choice
    intro v
    split
    · exact eod b (h false)
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h true)
  · exact eod b (h false)

theorem pairLoad (sz : Nat) (signed : Bool) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    FaultOrder (pairLoadProg sz signed rn rt rt2 off post wb wbU rtU tc) := by
  unfold pairLoadProg
  apply closed.bump
  apply closed.bump
  apply closed.bump
  apply accGpr
  intro acc
  apply base
  intro addr
  apply closed.test
  · refine call (fun _ h => h) (fun _ => trivial) ?_
    intro full
    apply bigEndian
    intro be
    apply pairEnd
    exact wbQuiet _ _ _ _
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  apply pairEnd
  exact wbQuiet _ _ _ _

theorem pairLoadNA (sz : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (rtU tc : Bool) :
    FaultOrder (pairLoadNAProg sz rn rt rt2 off rtU tc) := by
  unfold pairLoadNAProg
  apply closed.bump
  apply closed.bump
  apply closed.bump
  apply accGpr
  intro acc
  apply base
  intro addr
  apply closed.test
  · refine call (fun _ h => h) (fun _ => trivial) ?_
    intro full
    apply bigEndian
    intro be
    apply pairEnd
    exact speQuiet
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  apply pairEnd
  exact speQuiet

theorem pairStore (sz : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    FaultOrder (pairStoreProg sz rn rt rt2 off post wb wbU rtU tc) := by
  unfold pairStoreProg
  apply closed.bump
  apply closed.bump
  apply closed.bump
  apply accGpr
  intro acc
  apply base
  intro addr
  apply storeData
  intro d1
  apply storeData
  intro d2
  apply closed.test
  · apply closed.bump
    apply bigEndian
    intro be
    exact call (fun _ h => h) (fun _ => trivial) fun _ => wbEnd _ _ _ _
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  exact wbEnd _ _ _ _

theorem pairStoreNA (sz : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (rtU tc : Bool) :
    FaultOrder (pairStoreNAProg sz rn rt rt2 off rtU tc) := by
  unfold pairStoreNAProg
  apply closed.bump
  apply closed.bump
  apply closed.bump
  apply accGpr
  intro acc
  apply base
  intro addr
  apply storeData
  intro d1
  apply storeData
  intro d2
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  refine call (fun _ h => h) (fun _ => trivial) ?_
  intro _
  exact spe

end FaultOrder

private theorem censusLdnp : CensusFaultForm Ldnp.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Ldnp.D Ldnp.form.seeIndex [] ?_⟩
  intro b v
  unfold Ldnp.D
  apply FaultOrder.loadOverlap
  intro _
  apply FaultOrder.pairLoadNA

private theorem censusStnp : CensusFaultForm Stnp.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases Stnp.D Stnp.form.seeIndex [] ?_⟩
  intro b v
  unfold Stnp.D
  apply FaultOrder.loadOverlap
  intro _
  apply FaultOrder.pairStoreNA

private theorem censusLdpOffset : CensusFaultForm LdpOffset.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpOffset.D LdpOffset.form.seeIndex [] ?_⟩
  intro b v
  unfold LdpOffset.D
  apply FaultOrder.pairOverlap
  intro _ _ _
  apply FaultOrder.pairLoad

private theorem censusLdpPost : CensusFaultForm LdpPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpPost.D LdpPost.form.seeIndex [] ?_⟩
  intro b v
  unfold LdpPost.D
  apply FaultOrder.pairOverlap
  intro _ _ _
  apply FaultOrder.pairLoad

private theorem censusLdpPre : CensusFaultForm LdpPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpPre.D LdpPre.form.seeIndex [] ?_⟩
  intro b v
  unfold LdpPre.D
  apply FaultOrder.pairOverlap
  intro _ _ _
  apply FaultOrder.pairLoad

private theorem censusLdpswOffset : CensusFaultForm LdpswOffset.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpswOffset.D LdpswOffset.form.seeIndex [] ?_⟩
  intro b v
  unfold LdpswOffset.D
  apply FaultOrder.pairOverlap
  intro _ _ _
  apply FaultOrder.pairLoad

private theorem censusLdpswPost : CensusFaultForm LdpswPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpswPost.D LdpswPost.form.seeIndex [] ?_⟩
  intro b v
  unfold LdpswPost.D
  apply FaultOrder.pairOverlap
  intro _ _ _
  apply FaultOrder.pairLoad

private theorem censusLdpswPre : CensusFaultForm LdpswPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases LdpswPre.D LdpswPre.form.seeIndex [] ?_⟩
  intro b v
  unfold LdpswPre.D
  apply FaultOrder.pairOverlap
  intro _ _ _
  apply FaultOrder.pairLoad

private theorem censusStpOffset : CensusFaultForm StpOffset.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases StpOffset.D StpOffset.form.seeIndex [] ?_⟩
  intro b v
  unfold StpOffset.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.pairStore

private theorem censusStpPost : CensusFaultForm StpPost.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases StpPost.D StpPost.form.seeIndex [] ?_⟩
  intro b v
  unfold StpPost.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.pairStore

private theorem censusStpPre : CensusFaultForm StpPre.witness := by
  refine ⟨by decide +kernel, FaultOrder.eodCases StpPre.D StpPre.form.seeIndex [] ?_⟩
  intro b v
  unfold StpPre.D
  apply FaultOrder.storeOverlap
  intro _
  apply FaultOrder.pairStore

@[expose] noncomputable def formsGprPairs : List Form :=
  [Ldnp.form,
   Stnp.form,
   LdpOffset.form,
   LdpPost.form,
   LdpPre.form,
   LdpswOffset.form,
   LdpswPost.form,
   LdpswPre.form,
   StpOffset.form,
   StpPost.form,
   StpPre.form]

theorem checkedGprPairs : CheckedCensus formsGprPairs := by
  refine CheckedCensus.cons Ldnp.witness rfl censusLdnp ?_
  refine CheckedCensus.cons Stnp.witness rfl censusStnp ?_
  refine CheckedCensus.cons LdpOffset.witness rfl censusLdpOffset ?_
  refine CheckedCensus.cons LdpPost.witness rfl censusLdpPost ?_
  refine CheckedCensus.cons LdpPre.witness rfl censusLdpPre ?_
  refine CheckedCensus.cons LdpswOffset.witness rfl censusLdpswOffset ?_
  refine CheckedCensus.cons LdpswPost.witness rfl censusLdpswPost ?_
  refine CheckedCensus.cons LdpswPre.witness rfl censusLdpswPre ?_
  refine CheckedCensus.cons StpOffset.witness rfl censusStpOffset ?_
  refine CheckedCensus.cons StpPost.witness rfl censusStpPost ?_
  refine CheckedCensus.cons StpPre.witness rfl censusStpPre ?_
  exact CheckedCensus.nil

end
end IsaWitness.Std.Cycle.Proof
