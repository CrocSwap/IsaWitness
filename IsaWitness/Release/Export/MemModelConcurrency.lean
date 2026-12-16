/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunMT
public import IsaWitness.Std.MemModel.Export.Core
public import IsaWitness.Std.MemModel.Export.Concurrency
public section
/-!
# Release Export: concurrency consumers (Lane CO, stages C2 and C3)

Combines the N-thread bridge (`Bridge.Export.Concurrency`) with the cat-level theorems
(`DRFSC`, `Atomic`):

* `runMT_multiPE` (C3.1): every N-thread realisation of a bridge run is a `DRFSC.MultiPEExec`;
  `runMTX_multiPE` for realisations with run-level exclusive pairs (via `mtxLift`, since
  `MultiPEExec` does not mention `rmw`).
* `lxsx_run_atomic` (C2.3): a successful store-exclusive byte reads, through its paired
  load-exclusive, from the immediate `co`-predecessor of its write (no write intervenes).
* `drf_sc_run` (C3.2): DRF-SC per N-thread run execution; `local_drf_run`: local DRF.
* `crossAgentForward_of_drf` (C3.3): DRF plus an hb-compatible step order gives
  `CrossAgentForward`, the ordering fact of the C1 trace bridge.
* `seqAArch64_memory_of_run_DRF` (C3 Release consumer): from the WEAK N-thread premise
  `ConformsRunMT` (no boundary ordering), program-level data-race freedom and an hb-compatible
  step order give Option B's `SeqRunMemB` for every executed run.
-/

namespace IsaWitness.Release.Export.MemModelConcurrency
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Release.Export.MemModelRunB IsaWitness.Release.Export.MemModelRunMT

section
variable {R : RunTrace} {thr : Nat → Nat}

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

/-- **C3 local DRF on runs**: on any event set `P` free of data races, every `rf`, `co` and `fr`
edge between `P`-events of an N-thread run execution is in happens-before (with initial writes
first). Races outside `P` (e.g. a seqlock's data region) do not affect `P`. -/
theorem local_drf_run {v : Variant} (ex : CandidateExec (Conformance.RunEv R.toIface))
    (hr : Conformance.RealizesRunMT v R.toIface thr ex) (hc : Cat.Consistent v ex)
    {P : Conformance.RunEv R.toIface → Prop} (hdrf : DRFSC.DataRaceFreeAt v ex P) :
    (∀ w r, P w → P r → ex.rf w r → DRFSC.hbInit ex w r) ∧
    (∀ w₁ w₂, P w₁ → P w₂ → ex.co w₁ w₂ → DRFSC.hbInit ex w₁ w₂) ∧
    (∀ r w, P r → P w → ex.fr r w → DRFSC.hbInit ex r w) :=
  DRFSC.local_drf v ex (runMT_multiPE ex hr) hr.2.2.2.2.2.2.2.2.2.2.2.2 hc hdrf

end

/-- **C3 Release consumer**: from the weak N-thread premise `ConformsRunMT`, program-level
data-race freedom (every consistent realisation is `DataRaceFree`) and a step order compatible
with happens-before in every consistent realisation, every cycle of every user thread runs
Sail's `__TopLevel` from the chained sequential memory. -/
theorem seqAArch64_memory_of_run_DRF {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : Conformance.HwRunTrace → Nat → Prop)
    (hC2 : Conformance.ConformsRunMT C (RunOfMT ExecutesRun))
    (hdrf : ∀ R thr, ExecutesRun R thr →
      ∀ ex : CandidateExec (Conformance.RunEv R.toBridge.toIface),
        Conformance.RealizesRunMT C.variant R.toBridge.toIface thr ex →
        Cat.Consistent C.variant ex →
          DRFSC.DataRaceFree C.variant ex ∧
            Conformance.StepForward R.toBridge.toIface (DRFSC.hb ex))
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  refine seqRunMemB_of_crossAgentForward C.variant ExecutesRun StepOK ?_ hlog hobs hside hcov
    hrange hos
  intro R thr hR
  obtain ⟨ex, hr, hc⟩ := hC2 ⟨R.toIface, thr⟩ ⟨R, thr, hR, rfl⟩
  obtain ⟨hd, hcompat⟩ := hdrf R thr hR ex hr hc
  exact ⟨ex, hr, hc, crossAgentForward_of_drf ex hr hc hd hcompat⟩

end IsaWitness.Release.Export.MemModelConcurrency
