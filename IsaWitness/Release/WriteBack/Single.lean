/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Application
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Bridge Bridge.Thread Conformance
set_option autoImplicit false

namespace One
def thread (_ : Nat) := 0

variable {T : RunTrace} {v : Variant}

theorem samePo (R : Conformance.HwRunTrace) : runPo R = runPoMT R thread := by
  funext a b
  cases a <;> cases b <;> try rfl
  case step.step i e j f =>
    by_cases eq : i = j
    · subst j; simp [runPo,runPoMT]
    · simp only [runPo,runPoMT,dite_eq_right eq]
      cases R.steps[i] <;> cases R.steps[j] <;> simp [thread]

def code (n : Nat) := 2*n - 1

theorem stepCode (i : Nat) (st : RunStep) (y : st.toIface.evType) :
    (stepBaseEv i st.toIface y).tid.map code =
      match st.toIface with
      | .cycle _ => some (2 * thread i)
      | .atomic .. => some (2 * i + 1) := by
  cases st with
  | atomic =>
    change some (code (i + 1)) = some (2 * i + 1)
    unfold code
    congr 1
  | cycle x =>
    obtain ⟨e,he⟩ := y
    cases e with
    | inr => contradiction
    | inl k =>
      simp only [RunStep.toIface,stepBaseEv]
      split <;> rfl

theorem tid (a : RunEv T.toIface) :
    (runBaseEv T.toIface a).tid.map code = a.agentTid thread := by
  cases a with
  | init => rfl
  | step i e =>
    simp only [runBaseEv,RunEv.agentTid]
    revert e
    rw [toIface_step_get]
    exact stepCode _ _

theorem sameInt (i j : RunEv T.toIface) :
    (single T.toIface).intRel i j ↔ (mt T.toIface thread).intRel i j := by
  change (_ ∧ (runBaseEv T.toIface i).tid = (runBaseEv T.toIface j).tid) ↔
    ((i.agentTid thread).isSome = true ∧ i.agentTid thread = j.agentTid thread)
  rw [← tid,← tid j]
  change ((runBaseEv T.toIface i).tid.isSome = true ∧ _) ↔ _
  have inj (a b : Nat) : code a = code b ↔ a = b := by
    unfold code; constructor <;> intro h <;> omega
  cases (runBaseEv T.toIface i).tid <;> cases (runBaseEv T.toIface j).tid <;>
    simp [inj]

theorem shape : PEShape v (single T.toIface) := by
  have h := runSkelMT_shape (R := T) (thr := thread) (v := v)
  have po : (single T.toIface).po = (mt T.toIface thread).po := samePo _
  constructor
  · intro i j p
    rw [po] at p
    exact (sameInt i j).mpr (h.po_int i j p)
  · rw [po]; exact h.po_irrefl
  · rw [po]; exact h.po_trans
  · rw [po]
    exact fun i j p => h.po_total i j ((sameInt i j).mp p)
  · intro i p
    have u : (i.agentTid thread).isSome = true := h.read_pe i p
    rw [← tid,Option.isSome_map] at u
    exact u
  · exact h.all_exp
  · exact h.no_tag
  · exact h.loc_trans

theorem boundary {i j : Fin T.toIface.steps.length}
    {a : T.toIface.steps[i].evType} {b : T.toIface.steps[j].evType}
    (lt : i.val < j.val) (ne : RunEv.agentTid thread (.step i a : RunEv T.toIface) ≠
      RunEv.agentTid thread (.step j b : RunEv T.toIface)) :
    boundaryOrder T.toIface (.step i a) (.step j b) := by
  refine ⟨lt,?_⟩
  simp only [RunEv.isAtomic, RunEv.agentTid] at ne ⊢
  cases e : T.toIface.steps[i] <;> cases f : T.toIface.steps[j] <;> try solve | exact .inl rfl | exact .inr rfl
  rw [e,f] at ne
  exact (ne rfl).elim

variable {wb : RunEv T.toIface → Prop} {x : CandidateExec (Ev wb)}
  {f : Failures (RunEv T.toIface)}

theorem back (hr : Realizes v (single T.toIface) f wb x)
    {r} (hw : wb r) : ∃ i a, r = .step i a := by
  have u := (hr.failed r hw).1
  cases r with
  | init => contradiction
  | step => exact ⟨_,_,rfl⟩

theorem finite (hr : Realizes v (single T.toIface) f wb x) :
    ∃ l : List (RunEv T.toIface), ∀ r, wb r → r ∈ l := by
  refine ⟨List.ofFn fun j : Fin (runBs T).length => toRunEv T (.inl j),?_⟩
  intro r hw
  obtain ⟨i,a,rfl⟩ := back hr hw
  exact List.mem_ofFn.2 ⟨toLinIdx T i a,toRunEv_fromRunEv T (.step i a)⟩

theorem forward (hr : Realizes v (single T.toIface) f wb x) (hc : Cat.Consistent v x)
    (bd : Irreflexive (rPlus (rUnion (Cat.ob v x) (onRoot (boundaryOrder T.toIface))))) :
    CrossAgentForward T.toIface thread (collapse x) := by
  intro i j a b h ne
  obtain ⟨ag,edge⟩ := h
  by_cases lt : i.val < j.val
  · exact lt
  have ji : j.val < i.val := by omega
  have ext : x.extRel (.log (.step i a)) (.log (.step j b)) := fun p =>
    ag ((sameInt _ _).mp ((int_root hr _ _).mp p)).2
  have po : (single T.toIface).po = runPoMT T.toIface thread := samePo _
  exfalso
  rcases collapse_ext shape hr hc edge ext with
    ob|⟨r,hw,ob,p,_⟩|⟨r,hw,wa,p,ob,_⟩
  · exact bd _ (.tail (.single (.inr (show onRoot (boundaryOrder T.toIface)
      (.log (.step j b)) (.log (.step i a)) from boundary ji ag.symm))) (.inl ob))
  · obtain ⟨k,c,rfl⟩ := back hr hw
    have u := ((po_back_log hr).mp p).1
    rw [po] at u
    obtain ⟨le,eq⟩ := runPoMT_step_le u
    have br : onRoot (wb := wb) (boundaryOrder T.toIface)
        (.back (.step k c) hw) (.log (.step i a)) :=
      boundary (Nat.lt_of_le_of_lt le ji) (fun e => ag (e.symm.trans eq))
    exact bd _ (.tail (.single (.inr br)) (.inl ob))
  · obtain ⟨k,c,rfl⟩ := back hr hw
    have u := write_before_back hr wa p
    rw [po] at u
    obtain ⟨le,eq⟩ := runPoMT_step_le u
    have br : onRoot (wb := wb) (boundaryOrder T.toIface)
        (.log (.step j b)) (.back (.step k c) hw) :=
      boundary (Nat.lt_of_lt_of_le ji le) (fun e => ag (eq.trans e.symm))
    exact bd _ (.tail (.single (.inr br)) (.inl ob))

/-- A collapsed single-user witness gives the inputs of the MT replay proof at thread zero.
Only internal coherence is transported across the numbering of external agents. -/
theorem inputs (h : Ordered v (single T.toIface) f (boundaryOrder T.toIface)) :
    ∃ z, RealizesRunMT v T.toIface thread z ∧ Cat.Internal v z ∧
      CrossAgentForward T.toIface thread z := by
  obtain ⟨wb,x,hr,hc,bd⟩ := h
  have logged := collapse_logged shape hr hc (finite hr)
  have vis := collapse_internal shape hr hc
  have fw := forward hr hc bd
  let z := collapse x
  let y := {z with ev := fun i => {z.ev i with tid := i.agentTid thread}}
  have ey : y.ev = runBaseEvMT T.toIface thread := by
    funext i
    change {z.ev i with tid := i.agentTid thread} = _
    have e : z.ev = runBaseEv T.toIface := logged.1
    rw [e]; rfl
  refine ⟨y,?_,⟨vis.coRW,vis.coWM⟩,fw⟩
  obtain ⟨ev,p,r,a,l,s,d,c,o,val,tot,pe,wf⟩ := logged
  refine ⟨ey,p.trans (samePo _),r,a,l,s,d,c,o,val,tot,?_,?_⟩
  · intro i j co
    rw [ey]
    change (j.agentTid thread).isSome = true
    rw [← tid,Option.isSome_map]
    have u := pe i j co
    rw [ev] at u
    exact u
  · exact ⟨wf.rf_type,wf.rf_func,wf.co_loc,wf.co_irrefl,wf.co_trans,wf.co_total_same_loc,wf.rmw_type⟩

end One
end IsaWitness.Release.WriteBack
