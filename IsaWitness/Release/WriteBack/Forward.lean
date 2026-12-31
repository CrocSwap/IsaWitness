/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Edges
public import IsaWitness.Release.Export.MemModelRunMTStruct
public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
/-! ## User events -/

section
variable {R : Conformance.HwRunTrace} {thr : Nat → Nat}

/-- A read is an event of a user thread. -/
theorem isUser_of_read {k : Fin R.steps.length} {y : (R.steps[k]).evType}
    (h : (Conformance.runBaseEvMT R thr (.step k y)).isR = true) :
    Conformance.RunEv.IsUser (.step k y) := by
  have h' : (Conformance.stepBaseEv k.val R.steps[k] y).isR = true := h
  clear h
  simp only [Conformance.RunEv.IsUser]
  revert y
  generalize R.steps[k] = st
  intro y h'
  cases st with
  | cycle _ => exact True.intro
  | atomic _ _ => simp [Conformance.stepBaseEv, Event.isR] at h'

/-- An event of the same agent as a user event is a user event. -/
theorem isUser_of_agent {i k : Fin R.steps.length} {x : (R.steps[i]).evType}
    {y : (R.steps[k]).evType}
    (h : Conformance.RunEv.agentTid thr (.step i x) = Conformance.RunEv.agentTid thr (.step k y))
    (hu : Conformance.RunEv.IsUser (.step k y)) : Conformance.RunEv.IsUser (.step i x) := by
  simp only [Conformance.RunEv.agentTid, Conformance.RunEv.IsUser] at h hu ⊢
  revert h hu
  cases R.steps[i] with
  | cycle _ => intro _ _; exact True.intro
  | atomic _ _ =>
    cases R.steps[k] with
    | cycle _ =>
      intro h _
      have h' : some (2 * i.val + 1) = some (2 * thr k.val) := h
      injection h' with h'
      omega
    | atomic _ _ => intro _ hu; exact False.elim hu

end

section
variable {v : Variant} {R : RunTrace} {thr : Nat → Nat}

/-! ## The skeleton of a run has the shape of a multi-PE execution -/

theorem skel_tid (e : Conformance.RunEv R.toIface) :
    ((mt R.toIface thr).ev e).tid = Conformance.RunEv.agentTid thr e := rfl

theorem skel_locRel_iff (a c : Conformance.RunEv R.toIface) :
    (mt R.toIface thr).locRel v a c ↔
      locOf (fromRunEv R a) = locOf (fromRunEv R c) := by
  have ha := runBaseEv_agree R a
  have hc := runBaseEv_agree R c
  have hta : (evOfT (memFn R.init) (runObs R) (fromRunEv R a)).loc =
      some (locOf (fromRunEv R a)) := by
    cases fromRunEv R a <;> simp [evOfT, locOf]
  have htc : (evOfT (memFn R.init) (runObs R) (fromRunEv R c)).loc =
      some (locOf (fromRunEv R c)) := by
    cases fromRunEv R c <;> simp [evOfT, locOf]
  have hla : ((mt R.toIface thr).ev a).loc = some (locOf (fromRunEv R a)) :=
    ha.2.2.2.2.1.trans hta
  have hlc : ((mt R.toIface thr).ev c).loc = some (locOf (fromRunEv R c)) :=
    hc.2.2.2.2.1.trans htc
  have hsa : ((mt R.toIface thr).ev a).size = 1 := ha.2.2.2.2.2.1
  have hsc : ((mt R.toIface thr).ev c).size = 1 := hc.2.2.2.2.2.1
  unfold CandidateExec.locRel
  split
  · simp only [Event.overlapsLoc, hla, hlc, hsa, hsc, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h1, h2⟩; exact BitVec.eq_of_toNat_eq (by omega)
    · intro heq; rw [heq]; omega
  · simp only [Event.sameExactLoc, hla, hlc, beq_iff_eq]

theorem runSkelMT_shape : PEShape v (mt R.toIface thr) where
  po_int := by
    intro a c h
    obtain ⟨j1, j2, ha, _, hag, _⟩ := poMT_imp h
    show (Conformance.RunEv.agentTid thr a).isSome = true ∧ _
    refine ⟨?_, hag⟩
    cases a with
    | init _ => simp [fromRunEv] at ha
    | step i x => exact agentTid_step_isSome i x
  po_irrefl := by
    intro a h
    obtain ⟨j1, j2, ha, hc, _, hlt⟩ := poMT_imp h
    rw [ha] at hc; injection hc with hc; subst hc; exact Nat.lt_irrefl _ hlt
  po_trans := by
    intro a c d h1 h2
    obtain ⟨j1, j2, ha, hc, hag1, hlt1⟩ := poMT_imp h1
    obtain ⟨j2', j3, hc', hd, hag2, hlt2⟩ := poMT_imp h2
    rw [hc] at hc'; injection hc' with hc'; subst hc'
    exact poMT_of (hag1.trans hag2) ha hd (Nat.lt_trans hlt1 hlt2)
  po_total := by
    intro a c hint _ _ hne
    have hs : (Conformance.RunEv.agentTid thr a).isSome = true := hint.1
    have hag : Conformance.RunEv.agentTid thr a = Conformance.RunEv.agentTid thr c := hint.2
    have hstep : ∀ e : Conformance.RunEv R.toIface,
        (Conformance.RunEv.agentTid thr e).isSome = true → ∃ j, fromRunEv R e = .inl j := by
      intro e h
      cases e with
      | init _ => simp [Conformance.RunEv.agentTid] at h
      | step i x => exact ⟨_, rfl⟩
    obtain ⟨j1, ha⟩ := hstep a hs
    obtain ⟨j2, hc⟩ := hstep c (by rw [← hag]; exact hs)
    have hj : j1 ≠ j2 := fun h => by
      subst h; exact hne (fromRunEv_injective R (ha.trans hc.symm))
    rcases Nat.lt_or_gt_of_ne (fun h => hj (Fin.ext h)) with h | h
    · exact .inl (poMT_of hag ha hc h)
    · exact .inr (poMT_of hag.symm hc ha h)
  read_pe := by
    intro r hR
    show (Conformance.RunEv.agentTid thr r).isSome = true
    cases r with
    | init a =>
      simp [CandidateExec.R, CandidateExec.setOf, mt, Conformance.runBaseEvMT,
        Conformance.runBaseEv, Event.isR] at hR
    | step i x => exact agentTid_step_isSome i x
  all_exp := fun a _ => (runBaseEv_agree R a).2.2.1
  no_tag := by
    intro a h
    have h1 : (Conformance.runBaseEv R.toIface a).isTag = true := h
    rw [(runBaseEv_agree R a).2.2.2.1] at h1
    exact Bool.false_ne_true h1
  loc_trans := fun a c d h1 h2 =>
    (skel_locRel_iff a d).2 (((skel_locRel_iff a c).1 h1).trans ((skel_locRel_iff c d).1 h2))

theorem runSkelMTX_shape : PEShape v (exclusive R.toIface thr) :=
  have h := runSkelMT_shape (v := v) (R := R) (thr := thr)
  { po_int := h.po_int, po_irrefl := h.po_irrefl, po_trans := h.po_trans, po_total := h.po_total,
    read_pe := h.read_pe, all_exp := h.all_exp, no_tag := h.no_tag, loc_trans := h.loc_trans }

section
variable {facts : Failures (Conformance.RunEv R.toIface)}
variable {wb : Conformance.RunEv R.toIface → Prop} {ex : CandidateExec (WriteBack.Ev wb)}

/-- Every graph of the premises `ConformsRunMT`, `ConformsRunMTB`, `ConformsRunMTA` is a multi-PE
execution, so `DRFSC.drf_sc` and `DRFSC.local_drf` apply to it. -/
theorem runWb_multiPE
    (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex) :
    DRFSC.MultiPEExec v ex := multiPE runSkelMT_shape hr

theorem runWbX_multiPE
    (hr : WriteBack.Realizes v (exclusive R.toIface thr) facts wb ex) :
    DRFSC.MultiPEExec v ex := multiPE runSkelMTX_shape hr

/-- `MemModelConcurrency.lxsx_run_atomic` for the graphs of the premise `ConformsRunMTX`. If a
failed compare-and-swap between the pair writes back, `NoPoInterveningWrite` fails and nothing is claimed;
Arm permits that such a write clears the monitor or not. -/
theorem lxsx_run_atomic_wb
    (hr : WriteBack.Realizes v (exclusive R.toIface thr) facts wb ex)
    (hc : Cat.Consistent v ex) {r w : Conformance.RunEv R.toIface}
    (hp : Conformance.runLxsxMT R.toIface thr r w)
    (hnone : Conformance.NoPoInterveningWrite v ex (.log r) (.log w))
    {w0 : WriteBack.Ev wb} (hrf : ex.rf w0 (.log r)) :
    ex.co w0 (.log w) ∧ ∀ w', ex.co w0 w' → ¬ ex.co w' (.log w) := by
  have hrmw : ex.rmw (.log r) (.log w) := by
    rw [hr.rmw]
    show (exclusive R.toIface thr).rmw r w
    exact .inr hp
  exact Atomic.rmw_reads_co_pred (runWbX_multiPE hr) hr.wf hc hrmw hnone hrf

/-! ## The graph on the log events -/

theorem runWb_finite (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex) :
    ∃ l : List (Conformance.RunEv R.toIface), ∀ r, wb r → r ∈ l := by
  refine ⟨List.ofFn fun j : Fin (runBs R).length => toRunEv R (.inl j), fun r h => ?_⟩
  have hsh : PEShape v (mt R.toIface thr) := runSkelMT_shape
  have hs := hsh.read_pe r (hr.failed r h).1
  cases r with
  | init _ => exact absurd (show (none : Option Nat).isSome = true from hs) (by decide)
  | step i x => exact List.mem_ofFn.2 ⟨toLinIdx R i x, toRunEv_fromRunEv R (.step i x)⟩

/-! ## Cross-agent communication goes forward -/

/-- `po` between step events: the steps do not decrease, and the agent is the same. -/
theorem runPoMT_step_le {i k : Fin R.toIface.steps.length} {x : (R.toIface.steps[i]).evType}
    {y : (R.toIface.steps[k]).evType}
    (h : Conformance.runPoMT R.toIface thr (.step i x) (.step k y)) :
    i.val ≤ k.val ∧
      Conformance.RunEv.agentTid thr (.step i x) = Conformance.RunEv.agentTid thr (.step k y) := by
  obtain ⟨j1, j2, ha, hc, hag, hlt⟩ := poMT_imp h
  refine ⟨?_, hag⟩
  simp only [fromRunEv, Sum.inl.injEq] at ha hc
  subst ha hc
  rcases (toLinIdx_lt_iff R i k x y).1 hlt with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq (congrArg Fin.val h)

theorem extRel_of_agent (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex)
    {a c : Conformance.RunEv R.toIface}
    (hag : Conformance.RunEv.agentTid thr a ≠ Conformance.RunEv.agentTid thr c) :
    ex.extRel (.log a) (.log c) := fun hi => hag ((int_root hr (.log a) (.log c)).1 hi).2

/-- The step of a write-back between two events, in the two shapes of `collapse_ext`. -/
theorem back_step (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex)
    {r : Conformance.RunEv R.toIface} (h : wb r) :
    ∃ (k : Fin R.toIface.steps.length) (y : (R.toIface.steps[k]).evType),
      r = .step k y ∧ Conformance.RunEv.IsUser (.step k y) := by
  have hR := (hr.failed r h).1
  cases r with
  | init _ =>
    have hsh : PEShape v (mt R.toIface thr) := runSkelMT_shape
    have hs := hsh.read_pe _ hR
    exact absurd (show (none : Option Nat).isSome = true from hs) (by decide)
  | step k y => exact ⟨k, y, rfl, isUser_of_read (thr := thr) hR⟩

/-- **From the boundary premise.** -/
theorem crossAgentForward_of_blocks_wb
    (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex)
    (hc : Cat.Consistent v ex)
    (hbb : Irreflexive (rPlus (rUnion (Cat.ob v ex) (onRoot (Conformance.boundaryOrderMT R.toIface thr))))) :
    Conformance.CrossAgentForward R.toIface thr (collapse ex) := by
  intro i j a c hrel hne
  obtain ⟨hag, hrel⟩ := hrel
  rcases Nat.lt_or_ge i.val j.val with h | h
  · exact h
  · exfalso
    have hji : j.val < i.val := by
      have : i.val ≠ j.val := fun e => hne (Fin.ext e)
      omega
    rcases collapse_ext runSkelMT_shape hr hc hrel (extRel_of_agent hr hag) with
      hob | ⟨r, hw, hob, hpo, _⟩ | ⟨r, hw, wa, hpo, hob, _⟩
    · have hbd : WriteBack.onRoot (wb := wb) (Conformance.boundaryOrderMT R.toIface thr)
          (.log (.step j c)) (.log (.step i a)) := ⟨hji, Ne.symm hag⟩
      exact hbb _ (.tail (.single (.inr hbd)) (.inl hob))
    · obtain ⟨k, y, rfl, _⟩ := back_step hr hw
      obtain ⟨hle, hag'⟩ := runPoMT_step_le ((po_back_log hr).1 hpo).1
      have hbd : WriteBack.onRoot (wb := wb) (Conformance.boundaryOrderMT R.toIface thr)
          (.back (.step k y) hw) (.log (.step i a)) :=
        ⟨Nat.lt_of_le_of_lt hle hji, fun e => hag (e.symm.trans hag')⟩
      exact hbb _ (.tail (.single (.inr hbd)) (.inl hob))
    · obtain ⟨k, y, rfl, _⟩ := back_step hr hw
      have hle : i.val ≤ k.val ∧ Conformance.RunEv.agentTid thr (.step i a) =
          Conformance.RunEv.agentTid thr (.step k y) := by
        exact runPoMT_step_le (write_before_back hr wa hpo)
      have hbd : WriteBack.onRoot (wb := wb) (Conformance.boundaryOrderMT R.toIface thr)
          (.log (.step j c)) (.back (.step k y) hw) :=
        ⟨Nat.lt_of_lt_of_le hji hle.1, fun e => hag (hle.2.trans e.symm)⟩
      exact hbb _ (.tail (.single (.inr hbd)) (.inl hob))

/-- Two user events of distinct agents that communicate in the collapsed graph are in step order,
if the user events of the log have no data race and happens-before respects the step order. -/
theorem step_lt_of_drf_wb
    (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex)
    (hc : Cat.Consistent v ex) {Q : Conformance.RunEv R.toIface → Prop}
    (hdrf : RaceFreeW v ex (WriteBack.OnLog Q))
    (hcompat : Conformance.StepForward R.toIface (fun a c => hbW v ex (.log a) (.log c)))
    {i j : Fin R.toIface.steps.length} {a : (R.toIface.steps[i]).evType}
    {c : (R.toIface.steps[j]).evType} (hne : i ≠ j)
    (hQa : Q (.step i a)) (hQc : Q (.step j c))
    (hag : Conformance.RunEv.agentTid thr (.step i a) ≠ Conformance.RunEv.agentTid thr (.step j c))
    (hrel : (collapse ex).rf (.step i a) (.step j c) ∨ (collapse ex).co (.step i a) (.step j c) ∨
      (collapse ex).fr (.step i a) (.step j c)) : i.val < j.val :=
  hcompat i j a c
    (collapse_hbW runSkelMT_shape hr hc hdrf hQa hQc (agentTid_step_isSome i a)
      (agentTid_step_isSome j c) hrel (extRel_of_agent hr hag)) hne

/-- **From global data-race freedom of the log events.** -/
theorem crossAgentForward_of_drf_wb
    (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex)
    (hc : Cat.Consistent v ex)
    (hdrf : RaceFreeW v ex (WriteBack.OnLog fun _ => True))
    (hcompat : Conformance.StepForward R.toIface (fun a c => hbW v ex (.log a) (.log c))) :
    Conformance.CrossAgentForward R.toIface thr (collapse ex) := by
  intro i j a c hrel hne
  obtain ⟨hag, hrel⟩ := hrel
  exact step_lt_of_drf_wb (Q := fun _ => True) hr hc hdrf hcompat hne True.intro True.intro hag hrel

/-- **From the atomic-step premise and data-race freedom of the user events of the log.** -/
theorem crossAgentForward_of_atomic_drf_wb
    (hr : WriteBack.Realizes v (mt R.toIface thr) facts wb ex)
    (hc : Cat.Consistent v ex)
    (hba : Irreflexive (rPlus (rUnion (Cat.ob v ex) (onRoot (Conformance.atomicBoundaryOrderMT R.toIface)))))
    (hdrf : RaceFreeW v ex (WriteBack.OnLog Conformance.RunEv.IsUser))
    (hcompat : Conformance.StepForward R.toIface (fun a c => hbW v ex (.log a) (.log c))) :
    Conformance.CrossAgentForward R.toIface thr (collapse ex) := by
  intro i j a c hrel hne
  obtain ⟨hag, hrel⟩ := hrel
  by_cases hu : Conformance.RunEv.IsUser (.step i a) ∧ Conformance.RunEv.IsUser (.step j c)
  · exact step_lt_of_drf_wb hr hc hdrf hcompat hne hu.1 hu.2 hag hrel
  · rcases Nat.lt_or_ge i.val j.val with h | h
    · exact h
    · exfalso
      have hji : j.val < i.val := by
        have : i.val ≠ j.val := fun e => hne (Fin.ext e)
        omega
      rcases collapse_ext runSkelMT_shape hr hc hrel (extRel_of_agent hr hag) with
        hob | ⟨r, hw, hob, hpo, hRc⟩ | ⟨r, hw, wa, hpo, hob, hRc⟩
      · have hbd : WriteBack.onRoot (wb := wb) (Conformance.atomicBoundaryOrderMT R.toIface)
            (.log (.step j c)) (.log (.step i a)) := by
          refine ⟨hji, ?_⟩
          by_cases h1 : Conformance.RunEv.IsUser (.step i a)
          · exact .inl (fun h2 => hu ⟨h1, h2⟩)
          · exact .inr h1
        exact hba _ (.tail (.single (.inr hbd)) (.inl hob))
      · obtain ⟨k, y, rfl, _⟩ := back_step hr hw
        have hle := (runPoMT_step_le ((po_back_log hr).1 hpo).1).1
        have huc : Conformance.RunEv.IsUser (.step j c) := isUser_of_read (thr := thr) hRc
        have hbd : WriteBack.onRoot (wb := wb) (Conformance.atomicBoundaryOrderMT R.toIface)
            (.back (.step k y) hw) (.log (.step i a)) :=
          ⟨Nat.lt_of_le_of_lt hle hji, .inr fun hua => hu ⟨hua, huc⟩⟩
        exact hba _ (.tail (.single (.inr hbd)) (.inl hob))
      · -- `a` would be an event of the thread of a compare-and-swap, so both are user events
        obtain ⟨k, y, rfl, huk⟩ := back_step hr hw
        have huc : Conformance.RunEv.IsUser (.step j c) := isUser_of_read (thr := thr) hRc
        refine hu ⟨?_, huc⟩
        exact isUser_of_agent (runPoMT_step_le (write_before_back hr wa hpo)).2 huk

end
end

/-- The repaired weak premise and the user proof supply the three inputs needed for replay. -/
theorem replayInputs {R : RunTrace} {thr : Nat → Nat} {v : Variant}
    {facts : Failures (Conformance.RunEv R.toIface)}
    (h : Ordered v (mt R.toIface thr) facts (Conformance.atomicBoundaryOrderMT R.toIface))
    (u : UserCondition v R.toIface thr facts) :
    ∃ z, Conformance.RealizesRunMT v R.toIface thr z ∧ Cat.Internal v z ∧
      Conformance.CrossAgentForward R.toIface thr z := by
  obtain ⟨wb,ex,hr,hc,hb⟩ := h
  obtain ⟨d,f⟩ := u wb ex hr hc hb
  exact ⟨_,collapse_logged runSkelMT_shape hr hc (runWb_finite hr),
    collapse_internal runSkelMT_shape hr hc,crossAgentForward_of_atomic_drf_wb hr hc hb d f⟩

end IsaWitness.Release.WriteBack
