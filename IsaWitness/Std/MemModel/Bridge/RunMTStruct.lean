/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ObsChainMT
public import IsaWitness.Std.MemModel.Interface.RunMTX
public import IsaWitness.Std.MemModel.Export.Concurrency
public section
/-!
# Lane CO: structure of N-thread realisations (C3.1), run-level exclusives (C2.3), DRF (C3.2-3)

* `runPoMT_iff`-style facts: on a bridge run, N-thread `po` holds exactly between step events of
  the same agent in increasing linear (byte) order (`poMT_imp`, `poMT_of`).
* `runMT_multiPE` (C3.1): every N-thread realisation is a `DRFSC.MultiPEExec`.
* `mtxLift`: an `RealizesRunMTX` execution with its run-level exclusive pairs removed from
  `rmw`/`lxsx` is an `RealizesRunMT` execution (`mtxLift_realizes`); `MultiPEExec` does not
  mention `rmw`, so `runMTX_multiPE` transfers.
* `lxsx_run_atomic` (C2.3): a successful store-exclusive byte reads, through its paired
  load-exclusive, from the immediate `co`-predecessor of its write.
* `drf_sc_run` (C3.2): DRF-SC per N-thread run execution.
* `crossAgentForward_of_drf` (C3.3): DRF plus an hb-compatible step order gives
  `CrossAgentForward`, the ordering fact of the C1 trace bridge.
-/

open Sail Sail.ConcurrencyInterfaceV1

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel Thread

theorem localLt_of_stepPo_aux_MT (st : RunStep) (y1 y2 : st.toIface.evType)
    (h : Conformance.stepPo st.toIface y1 y2) :
    (localIdxOf st y1).val < (localIdxOf st y2).val := by
  cases st with
  | atomic _ _ => exact h
  | cycle c =>
    rcases y1 with ⟨a1, h1⟩; rcases y2 with ⟨a2, h2⟩
    cases a1 with
    | inr _ => simp [Bridge.toIface, toExec, evOf] at h1
    | inl k1 =>
      cases a2 with
      | inr _ => simp [Bridge.toIface, toExec, evOf] at h2
      | inl k2 =>
        obtain ⟨i, j, hi, hj, hlt⟩ := h
        injection hi with hi; injection hj with hj; subst hi hj; exact hlt

theorem localLt_of_stepPo_MT (R : RunTrace) (i : Fin R.toIface.steps.length)
    (e1 e2 : (R.toIface.steps[i]).evType) (h : Conformance.stepPo R.toIface.steps[i] e1 e2) :
    (runEvLocalIdx R i e1).val < (runEvLocalIdx R i e2).val := by
  have hstep := toIface_step_get R i
  have hcast : ∀ {s1 s2 : Conformance.HwRunStep} (h : s1 = s2) (a b : s1.evType),
      Conformance.stepPo s1 a b ↔ Conformance.stepPo s2 (h ▸ a) (h ▸ b) := by
    intro s1 s2 h a b; cases h; exact Iff.rfl
  rw [hcast hstep e1 e2] at h
  exact localLt_of_stepPo_aux_MT _ _ _ h

section
variable {R : RunTrace} {thr : Nat → Nat}

theorem agentTid_step_isSome (i : Fin R.toIface.steps.length) (x : (R.toIface.steps[i]).evType) :
    (Conformance.RunEv.agentTid thr (.step i x)).isSome = true := by
  simp only [Conformance.RunEv.agentTid]
  split <;> rfl

/-- N-thread `po` relates step events of the same agent in increasing linear order. -/
theorem poMT_imp {a b : Conformance.RunEv R.toIface} (h : Conformance.runPoMT R.toIface thr a b) :
    ∃ j1 j2 : Fin (runBs R).length, fromRunEv R a = .inl j1 ∧ fromRunEv R b = .inl j2 ∧
      Conformance.RunEv.agentTid thr a = Conformance.RunEv.agentTid thr b ∧ j1.val < j2.val := by
  cases a with
  | init _ => cases b <;> simp [Conformance.runPoMT] at h
  | step i1 x1 =>
    cases b with
    | init _ => simp [Conformance.runPoMT] at h
    | step i2 x2 =>
      refine ⟨toLinIdx R i1 x1, toLinIdx R i2 x2, rfl, rfl, ?_⟩
      by_cases hi : i1 = i2
      · subst hi
        simp only [Conformance.runPoMT, ↓reduceDIte] at h
        exact ⟨rfl, (toLinIdx_lt_iff R i1 i1 x1 x2).2
          (.inr ⟨rfl, localLt_of_stepPo_MT R i1 x1 x2 h⟩)⟩
      · simp only [Conformance.runPoMT, hi, ↓reduceDIte] at h
        have hcyc : ∃ c1 c2, R.toIface.steps[i1] = .cycle c1 ∧ R.toIface.steps[i2] = .cycle c2 ∧
            i1.val < i2.val ∧ thr i1.val = thr i2.val := by
          revert h
          cases R.toIface.steps[i1] <;> cases R.toIface.steps[i2] <;> simp
        obtain ⟨c1, c2, hs1, hs2, hlt, hthr⟩ := hcyc
        refine ⟨?_, (toLinIdx_lt_iff R i1 i2 x1 x2).2 (.inl hlt)⟩
        simp only [Conformance.RunEv.agentTid, hs1, hs2, hthr]

/-- Step events of the same agent in increasing linear order are N-thread `po`-related. -/
theorem poMT_of {a b : Conformance.RunEv R.toIface}
    (hag : Conformance.RunEv.agentTid thr a = Conformance.RunEv.agentTid thr b)
    {j1 j2 : Fin (runBs R).length} (ha : fromRunEv R a = .inl j1) (hb : fromRunEv R b = .inl j2)
    (hlt : j1.val < j2.val) : Conformance.runPoMT R.toIface thr a b := by
  cases a with
  | init _ => simp [fromRunEv] at ha
  | step i1 x1 =>
    cases b with
    | init _ => simp [fromRunEv] at hb
    | step i2 x2 =>
      simp only [fromRunEv, Sum.inl.injEq] at ha hb
      subst ha hb
      rcases (toLinIdx_lt_iff R i1 i2 x1 x2).1 hlt with histep | ⟨rfl, hloc⟩
      · have hne : i1 ≠ i2 := fun heq => by subst heq; omega
        simp only [Conformance.runPoMT, hne, ↓reduceDIte]
        simp only [Conformance.RunEv.agentTid] at hag
        revert hag
        cases R.toIface.steps[i1] <;> cases R.toIface.steps[i2] <;>
          simp only [Option.some.injEq] <;> omega
      · simp only [Conformance.runPoMT, ↓reduceDIte]
        exact stepPo_of_localLt_MT R i1 x1 x2 hloc

/-- **C3.1**: every N-thread realisation of a bridge run is a multi-PE EL0 execution. -/
theorem runMT_multiPE {v : Variant} (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) : DRFSC.MultiPEExec v ex := by
  have hrS := stShadow_realizes hr
  have hev := hr.1
  have hpo := hr.2.1
  have htid : ∀ e, (ex.ev e).tid = Conformance.RunEv.agentTid thr e := fun e => by rw [hev]; rfl
  have hstep_of_some : ∀ e, (ex.ev e).tid.isSome = true →
      ∃ j, fromRunEv R e = .inl j := by
    intro e h
    cases e with
    | init _ => rw [htid] at h; simp [Conformance.RunEv.agentTid] at h
    | step i x => exact ⟨_, rfl⟩
  refine
    { po_int := ?_, po_irrefl := ?_, po_trans := ?_, po_total_int := ?_, init_co_min := ?_,
      read_pe := ?_, all_exp_m := fun a _ => mt_Exp hr a, no_tag := fun a => mt_notTag hr a,
      locRel_trans := ?_, rf_total := hr.2.2.2.2.2.2.2.2.2.2.1, rf_val := hr.2.2.2.2.2.2.2.2.2.1 }
  · intro a b h
    rw [hpo] at h
    obtain ⟨j1, j2, ha, hb, hag, _⟩ := poMT_imp h
    refine ⟨?_, by rw [htid, htid, hag]⟩
    rw [htid]
    cases a with
    | init _ => simp [fromRunEv] at ha
    | step i x => exact agentTid_step_isSome i x
  · intro a h
    rw [hpo] at h
    obtain ⟨j1, j2, ha, hb, _, hlt⟩ := poMT_imp h
    rw [ha] at hb; injection hb with hb; subst hb; exact Nat.lt_irrefl _ hlt
  · intro a b c h1 h2
    rw [hpo] at h1 h2 ⊢
    obtain ⟨j1, j2, ha, hb, hag1, hlt1⟩ := poMT_imp h1
    obtain ⟨j2', j3, hb', hc, hag2, hlt2⟩ := poMT_imp h2
    rw [hb] at hb'; injection hb' with hb'; subst hb'
    exact poMT_of (hag1.trans hag2) ha hc (Nat.lt_trans hlt1 hlt2)
  · intro a b hint _ _ _ _ hne
    rw [hpo]
    have hag : Conformance.RunEv.agentTid thr a = Conformance.RunEv.agentTid thr b := by
      rw [← htid, ← htid]; exact hint.2
    obtain ⟨j1, ha⟩ := hstep_of_some a hint.1
    obtain ⟨j2, hb⟩ := hstep_of_some b (hint.2 ▸ hint.1)
    have hj : j1 ≠ j2 := fun h => by
      subst h; exact hne (fromRunEv_injective R (ha.trans hb.symm))
    rcases Nat.lt_or_gt_of_ne (fun h => hj (Fin.ext h)) with h | h
    · exact .inl (poMT_of hag ha hb h)
    · exact .inr (poMT_of hag.symm hb ha h)
  · intro a b hco
    exact hr.2.2.2.2.2.2.2.2.2.2.2.1 a b hco
  · intro r hR
    show (ex.ev r).tid.isSome = true
    rw [htid]
    cases r with
    | init a =>
      have := (shadow_R_iff hr _).2 hR
      rw [runEv_R_iff hrS] at this
      simp [fromRunEv, isWr] at this
    | step i x => exact agentTid_step_isSome i x
  · intro a b c h1 h2
    rw [← shadow_locRel_iff hr, runEv_locRel_iff hrS] at h1 h2 ⊢
    exact h1.trans h2

/-- An `RealizesRunMTX` execution with the run-level exclusive pairs removed. -/
@[expose] def mtxLift (R : RunTrace) (ex : CandidateExec (Conformance.RunEv R.toIface)) :
    CandidateExec (Conformance.RunEv R.toIface) :=
  { ex with rmw := Conformance.liftCycleRel R.toIface (fun tr => tr.base.rmw),
            lxsx := Conformance.liftCycleRel R.toIface (fun tr => tr.base.lxsx) }

theorem mtxLift_realizes {v : Variant} {ex : CandidateExec (Conformance.RunEv R.toIface)}
    (hX : Conformance.RealizesRunMTX v R.toIface thr ex) :
    Conformance.RealizesRunMT v R.toIface thr (mtxLift R ex) := by
  obtain ⟨hev, hpo, hrmw, hamo, hlxsx, hsm, hd, hcc, ho, hval, htot, hmin, hwf⟩ := hX
  refine ⟨hev, hpo, rfl, hamo, rfl, hsm, hd, hcc, ho, hval, htot, hmin, ?_⟩
  exact
    { rf_type := hwf.rf_type, rf_func := hwf.rf_func, co_loc := hwf.co_loc,
      co_irrefl := hwf.co_irrefl, co_trans := hwf.co_trans,
      co_total_same_loc := hwf.co_total_same_loc
      rmw_type := fun r w h => hwf.rmw_type r w (by rw [hrmw]; exact .inl h) }

/-- `MultiPEExec` for run executions with run-level exclusive pairs. -/
theorem runMTX_multiPE {v : Variant} (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hX : Conformance.RealizesRunMTX v R.toIface thr ex) : DRFSC.MultiPEExec v ex :=
  have h := runMT_multiPE (mtxLift R ex) (mtxLift_realizes hX)
  { po_int := h.po_int, po_irrefl := h.po_irrefl, po_trans := h.po_trans,
    po_total_int := h.po_total_int, init_co_min := h.init_co_min, read_pe := h.read_pe,
    all_exp_m := h.all_exp_m, no_tag := h.no_tag, locRel_trans := h.locRel_trans,
    rf_total := h.rf_total, rf_val := h.rf_val }

/-- **C2.3**: a successful store-exclusive byte reads, through its paired load-exclusive, from the
immediate `co`-predecessor of its write: no other write intervenes. -/
theorem lxsx_run_atomic {v : Variant} (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hX : Conformance.RealizesRunMTX v R.toIface thr ex) (hc : Cat.Consistent v ex)
    {r w : Conformance.RunEv R.toIface} (hp : Conformance.runLxsxMT R.toIface thr r w)
    (hnone : Conformance.NoPoInterveningWrite v ex r w)
    {w0 : Conformance.RunEv R.toIface} (hrf : ex.rf w0 r) :
    ex.co w0 w ∧ ∀ w', ex.co w0 w' → ¬ ex.co w' w := by
  have hrmw : ex.rmw r w := by rw [hX.2.2.1]; exact .inr hp
  exact Atomic.rmw_reads_co_pred (runMTX_multiPE ex hX) hX.2.2.2.2.2.2.2.2.2.2.2.2 hc hrmw
    hnone hrf

/-- **C3.2**: DRF-SC for N-thread run executions. -/
theorem drf_sc_run {v : Variant} (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hdrf : DRFSC.DataRaceFree v ex) : DRFSC.SequentiallyConsistent ex :=
  DRFSC.drf_sc v ex (runMT_multiPE ex hr) hr.2.2.2.2.2.2.2.2.2.2.2.2 hc hdrf

/-- **C3.3**: data-race freedom plus a step order compatible with happens-before gives the C1
bridge's ordering fact, so `obs_chain_cycle_MT` applies under the weak premise alone. -/
theorem crossAgentForward_of_drf {v : Variant} (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    (hdrf : DRFSC.DataRaceFree v ex)
    (hcompat : Conformance.StepForward R.toIface (DRFSC.hb ex)) :
    Conformance.CrossAgentForward R.toIface thr ex := by
  intro i j a b hrel hne
  obtain ⟨_, hrel⟩ := hrel
  have hsc : DRFSC.scStep ex (.step i a) (.step j b) := by
    rcases hrel with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hhb := DRFSC.scStep_sub_hbInit v ex (runMT_multiPE ex hr) hr.2.2.2.2.2.2.2.2.2.2.2.2 hc
    hdrf _ _ hsc
  rcases hhb with ⟨hinit, _⟩ | ⟨_, _, hhb⟩
  · exfalso
    have h : (ex.ev (.step i a)).tid = none := hinit
    rw [hr.1] at h
    have := agentTid_step_isSome (thr := thr) i a
    simp_all [Conformance.runBaseEvMT]
  · exact hcompat i j a b hhb hne

end

end IsaWitness.Std.MemModel.Bridge
