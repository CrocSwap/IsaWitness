/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Application
public import IsaWitness.Release.WriteBack.DRF
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Bridge Conformance DRFSC CatEmbed
set_option autoImplicit false

/-- The previous user obligations on each consistent logged execution at atomic boundaries. -/
def LoggedUserCondition (v : Variant) (R : Conformance.HwRunTrace) (t : Nat → Nat) :=
  ∀ x, RealizesRunMT v R t x → Cat.Consistent v x → BlocksAtAtomicMT v R x →
    DataRaceFreeAt v x RunEv.IsUser ∧ StepForward R (hb x)

section
variable {E : Type} {v : Variant} {x : CandidateExec E} {w r : E}

theorem seqLoc (mp : MultiPEExec v x) (wf : x.WellFormed v) {s : E}
    (seq : RelSeq x w s) (rf : x.rf s r) : x.locRel v w r := by
  induction seq generalizing r with
  | refl => exact (wf.rf_type _ _ rf).2.2
  | step _ edge _ pair ih =>
    exact mp.locRel_trans _ _ _ (ih edge) (mp.locRel_trans _ _ _
      (wf.rmw_type _ _ pair).2.2.2 (wf.rf_type _ _ rf).2.2)

/-- Even a relayed synchronization conflicts at its endpoints. -/
theorem sync_conflict (mp : MultiPEExec v x) (wf : x.WellFormed v)
    (h : syncW v x w r) : Conflicting v x w r := by
  obtain ⟨hw,_,hr,_,path⟩ := h
  have mw := m_of_w hw
  have mr := m_of_r hr
  refine ⟨mp.all_exp_m _ mw,mw,mp.all_exp_m _ mr,mr,
    fun e => not_r_and_w hr (e ▸ hw),sameLoc_of mp mw mr ?_,.inl hw⟩
  rcases path with ⟨s,seq,rf,_⟩|⟨s,a,b,seq,rf,_,pair,l⟩
  · exact seqLoc mp wf seq rf
  · obtain ⟨_,⟨_,⟨rfl,_⟩,⟨p,sl⟩,_⟩,rfl,_⟩ := l
    exact mp.locRel_trans _ _ _ (seqLoc mp wf seq rf) (mp.locRel_trans _ _ _
      (wf.rmw_type _ _ pair).2.2.2
      (locRel_of_sameLoc mp sl))

/-- Old DRF forces the forward orientation, since the reverse would close an hbW cycle. -/
theorem hbW_old_of_drf (mp : MultiPEExec v x) (wf : x.WellFormed v)
    (hc : Cat.Consistent v x) {P : E → Prop} (drf : DataRaceFreeAt v x P)
    (ends : ∀ i j, syncW v x i j → P i ∧ P j ∧ isPE x i) (path : hbW v x w r) :
    hb x w r := by
  have one {i j : E} (edge : rUnion (poExpM x) (syncW v x) i j) : hb x i j := by
    rcases edge with po|sy
    · exact .single (.inl po)
    have conflict := sync_conflict mp wf sy
    have both : hb x i j ∨ hb x j i := by
      by_cases hi : x.intRel i j
      · obtain ⟨a,b,c,d,e,_⟩ := conflict
        exact (mp.po_total_int _ _ hi a b c d e).imp
          (fun p => .single (.inl ⟨a,b,c,d,p⟩)) (fun p => .single (.inl ⟨c,d,a,b,p⟩))
      obtain ⟨u,z,pe⟩ := ends i j sy
      exact drf i j u z pe (mp.read_pe _ sy.2.2.1) conflict hi
    exact both.resolve_right fun rev => Wide.irrefl v x mp wf hc i
      (TransGen.trans (.single (.inr sy)) (hb_sub_hbW rev))
  induction path with
  | single p => exact one p
  | tail _ p ih => exact TransGen.trans ih (one p)
end

variable {T : RunTrace} {t : Nat → Nat} {v : Variant}
  {x : CandidateExec (Ev (noReads (E := RunEv T.toIface)))}

theorem userRelease {R : Conformance.HwRunTrace} {i : RunEv R}
    (l : (runBaseEvMT R t i).isRelease = true) :
    i.IsUser ∧ (runBaseEvMT R t i).tid.isSome = true := by
  cases i with
  | init => contradiction
  | step k e =>
    refine ⟨?_,?_⟩
    case refine_2 =>
      change (RunEv.agentTid t (.step k e : RunEv R)).isSome = true
      simp only [RunEv.agentTid]
      cases R.steps[k] <;> rfl
    change (stepBaseEv k.val R.steps[k] e).isRelease = true at l
    simp only [RunEv.IsUser]
    revert e
    generalize R.steps[k] = st
    intro e l
    cases st with
    | cycle => trivial
    | atomic => contradiction

theorem lift_drf (drf : DataRaceFreeAt v (pull x Ev.log) RunEv.IsUser) :
    DataRaceFreeAt v x (OnLog RunEv.IsUser) := by
  rintro _ _ ⟨a,rfl,ua⟩ ⟨b,rfl,ub⟩ pa pb ⟨e,m,f,n,ne,l,w⟩ ext
  have old := drf a b ua ub pa pb ⟨e,m,f,n,fun h => ne (congrArg _ h),sameLoc_bwd a b l,w⟩ ext
  have up : Fwd Ev.log (hb (pull x Ev.log)) (hb x) := fwd_plus (fun _ _ p => p)
  exact old.imp (up a b) (up b a)

theorem down_hb : ∀ a b, hb x a b → hb (pull x Ev.log) a.root b.root := by
  have down : Fwd Ev.root (hb x) (hb (pull x Ev.log)) := by
    apply fwd_plus
    intro i j p
    cases i <;> cases j <;> first | exact p | contradiction
  exact down

/-- Every existing user proof transfers unchanged when all atomic reads have logged writes. -/
theorem quiet_user (q : Quiet (mt T.toIface t)) (old : LoggedUserCondition v T.toIface t) :
    UserCondition v T.toIface t (marks T) := by
  intro wb z h hc ac
  have eq := quiet_empty q h
  subst wb
  have bound : BlocksAtAtomicMT v T.toIface (pull z Ev.log) := by
    have u : Fwd (Ev.log (wb := noReads)) (atomicBoundaryOrderMT T.toIface)
        (onRoot (atomicBoundaryOrderMT T.toIface)) := fun _ _ p => p
    have k := fwd_plus (fwd_union (ob_fwd (v := v) (logEmbedding z)) u)
    exact fun i p => ac _ (k i i p)
  obtain ⟨drf,fw⟩ := old _ (recover h) (consistent_pull (logEmbedding z) h.wf hc) bound
  have hd := lift_drf drf
  refine ⟨raceFreeW_of _ hd,?_⟩
  intro i j a b p ne
  apply fw i j a b _ ne
  apply down_hb (.log (.step i a)) (.log (.step j b))
  apply hbW_old_of_drf (runWb_multiPE h) h.wf hc hd _ p
  rintro (w|⟨_,hw⟩) (r|⟨_,hr⟩) sy
  all_goals try contradiction
  have l : (z.ev (.log w)).isRelease = true := sy.2.1
  have rd : (z.ev (.log r)).isR = true := sy.2.2.1
  rw [h.ev] at l rd
  obtain ⟨uw,pe⟩ := userRelease (R := T.toIface) (t := t) (i := w) l
  refine ⟨⟨w,rfl,uw⟩,⟨r,rfl,?_⟩,?_⟩
  · cases r with
    | init => contradiction
    | step => exact isUser_of_read (thr := t) rd
  · unfold isPE
    rw [h.ev]
    exact pe
end IsaWitness.Release.WriteBack
