/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public section
/-!
# B3: the bridge's hardware runs as C2's observed traces (`Conformance.HwTrace`, V2)

`toIface x` is the C2 observed trace (`Conformance.HwTrace`, launch-1's interface) of a bridge
hardware run `x`: carrier the byte events, base `toExec`, observations the observed bytes
zero-extended. `realizesV2_bridge`: every `Conformance.RealizesTraceV2` execution of `toIface x`
(rf total on reads) is a bridge `RealizesTrace` execution, i.e. `x.exec srcf` for a valid source
choice. Then:

* `singlePE_obligationV2`: C2's O-B3b (`BridgeTraceSinglePEObligationV2`) for every deployment
  whose executed traces are bridge traces (`SailFormat`, the trace is in Sail's log format; it
  says nothing about the observed values).
* `obs_eq_replay_seq`, `userSCRun_obligationV2`: C2's O-B3c (`BridgeTraceUserSCRunObligationV2`,
  stated with `SinglePE.Sequential`) with the predicate `ObsIsReplay`: a sequential realizing
  execution of a covered, in-range bridge trace observes the replay values. The run-level
  conclusion is `b3_userCycleSCRun` (`Export.Core`). Proved from `Sequential`'s `no_future_rf` and
  `no_stale_rf`, the same way `obs_eq_replay` uses `coRW` and `coWM`.
-/

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel Thread

/-- The observations of a bridge trace on its events (writes and initial writes: unused). -/
@[expose] def obsIface (x : HwTrace) : BEv x.bs → BitVec 64
  | .inl i => (x.obs i).zeroExtend 64
  | .inr _ => 0

/-- The C2 observed trace of a bridge hardware run. -/
@[expose] def toIface (x : HwTrace) : Conformance.HwTrace :=
  ⟨BEv x.bs, toExec x.bs (memFn x.mem), obsIface x, x.singleThreaded⟩

/-- A deployment whose executed traces are bridge traces (Sail log format). -/
@[expose] def SailFormat (Executes : Conformance.HwTrace → Prop) : Prop :=
  ∀ tr, Executes tr → ∃ x, tr = toIface x

theorem zext_inj {a b : BitVec 8} (h : a.zeroExtend 64 = b.zeroExtend 64) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h' := congrArg BitVec.toNat h
  have ha : a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (by decide)
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h'
  exact h'

theorem ev_iface (x : HwTrace) (ex : CandidateExec (BEv x.bs))
    (h : ∀ e, ex.ev e = if ((toIface x).base.ev e).isR then
      { (toIface x).base.ev e with val := (toIface x).obs e } else (toIface x).base.ev e) :
    ex.ev = evOfT (memFn x.mem) x.obs := by
  funext e
  rw [h e]
  cases e with
  | inl i =>
    simp only [HwTrace.bs] at *
    by_cases hw : (Thread.bytesOfLog Thread.armCls x.log x.mem 0 0)[i.val].isWrite = true <;>
      simp [toIface, toExec, evOf, evOfT, obsIface, Event.isR, evVal, hw]
  | inr a => simp [toIface, toExec, evOf, evOfT, Event.isR]

/-- Every `RealizesTraceV2` execution of `toIface x` is a bridge realization of `x`. -/
theorem realizesV2_bridge (v : Variant) (x : HwTrace) (ex : CandidateExec (BEv x.bs))
    (h : Conformance.RealizesTraceV2 v (toIface x) ex) : RealizesTrace x ex := by
  classical
  obtain ⟨⟨hev, hpo, hco, hrmw, hamo, hlxsx, hsm, hd, hcc, ho, hval, hwf⟩, htot⟩ := h
  have hev' := ev_iface x ex hev
  have hW : ∀ e, ex.W e ↔ isWr e = true := fun e => by
    show (ex.ev e).isW = true ↔ _
    rw [hev']; exact W_iffT (memFn x.mem) x.obs (src x.bs) e
  have hR : ∀ e, ex.R e ↔ isWr e = false := fun e => by
    show (ex.ev e).isR = true ↔ _
    rw [hev']; exact R_iffT (memFn x.mem) x.obs (src x.bs) e
  have hL : ∀ a b, ex.locRel v a b ↔ locOf a = locOf b := fun a b => by
    unfold CandidateExec.locRel
    rw [hev']; exact locRel_iffT (memFn x.mem) x.obs (src x.bs) v a b
  let srcf : Fin x.bs.length → BEv x.bs := fun i =>
    if hr : x.bs[i].isWrite = false then Classical.choose (htot (.inl i) ((hR _).2 hr))
    else .inl i
  have hsrc : ∀ i (hr : x.bs[i].isWrite = false), ex.rf (srcf i) (.inl i) := by
    intro i hr
    simp only [srcf, hr, reduceDIte]
    exact Classical.choose_spec (htot (.inl i) ((hR _).2 hr))
  have hvs : ValidSrc (memFn x.mem) x.obs srcf := by
    refine ⟨fun i hr => (hW _).1 (hwf.rf_type _ _ (hsrc i hr)).1,
      fun i hr => (hL _ _).1 (hwf.rf_type _ _ (hsrc i hr)).2.2, fun i hr => ?_⟩
    have hv := hval _ _ (hsrc i hr)
    rw [hev', evOfT_val _ ((hW _).1 (hwf.rf_type _ _ (hsrc i hr)).1)] at hv
    simp only [evOfT, hr, Bool.false_eq_true, ite_false] at hv
    exact zext_inj hv
  have hrf : ex.rf = fun w r =>
      ∃ i : Fin x.bs.length, r = .inl i ∧ x.bs[i].isWrite = false ∧ w = srcf i := by
    funext w r
    apply propext
    constructor
    · intro hwr
      have hr := (hR r).1 (hwf.rf_type w r hwr).2.1
      cases r with
      | inl i =>
        exact ⟨i, rfl, hr, hwf.rf_func _ _ _ hwr (hsrc i hr)⟩
      | inr a => simp [isWr] at hr
    · rintro ⟨i, rfl, hr, rfl⟩
      exact hsrc i hr
  obtain ⟨sf, hvs', hrf'⟩ : ∃ sf, ValidSrc (memFn x.mem) x.obs sf ∧ ex.rf = fun w r =>
      ∃ i : Fin x.bs.length, r = .inl i ∧ x.bs[i].isWrite = false ∧ w = sf i :=
    ⟨srcf, hvs, hrf⟩
  clear hrf hvs hsrc srcf hL hR hW htot hval hwf hev
  refine ⟨sf, hvs', ?_⟩
  cases ex
  simp only at hev' hpo hco hrmw hamo hlxsx hsm hd hcc ho hrf'
  subst hev' hpo hco hrmw hamo hlxsx hsm hd hcc ho hrf'
  rfl

/-- C2's O-B3b (V2) for a deployment whose traces are bridge traces. -/
theorem singlePE_obligationV2 (v : Variant) (Executes : Conformance.HwTrace → Prop)
    (hfmt : SailFormat Executes) : Conformance.BridgeTraceSinglePEObligationV2 v Executes := by
  intro tr ex hx _ hR
  obtain ⟨x, rfl⟩ := hfmt tr hx
  exact realizesTrace_singlePE v x ex (realizesV2_bridge v x ex hR)

namespace Thread
variable {bs : List BAcc} {m0 : Addr → BitVec 8} {obs : Fin bs.length → BitVec 8}
  {srcf : Fin bs.length → BEv bs}

/-- `Sequential` version of `srcf_eq_src` (`no_future_rf`, `no_stale_rf`). -/
theorem srcf_eq_src_seq (v : Variant) (h : ValidSrc m0 obs srcf)
    (hs : SinglePE.Sequential v (traceExec bs m0 obs srcf)) (i : Fin bs.length)
    (hr : bs[i].isWrite = false) : srcf i = src bs i := by
  have hwr := h.wr i hr
  have hloc := h.loc i hr
  have hrf : (traceExec bs m0 obs srcf).rf (srcf i) (.inl i) := ⟨i, rfl, hr, rfl⟩
  have stale : ∀ k : Fin bs.length, k < i → bs[k].isWrite = true →
      bs[k].addr = bs[i].addr → coB (srcf i) (.inl k) → False := by
    intro k hki hkw hka hco
    exact hs.no_stale_rf (srcf i) (.inl k) (.inl i) (exp_T _) ((W_iffT m0 obs srcf _).2 hkw)
      (exp_T _) ((R_iffT m0 obs srcf _).2 hr) (po_T k i hki) (sameLoc_T v _ _ hka) hrf hco
  unfold src
  cases hsi : srcf i with
  | inl j =>
    rw [hsi] at hwr hloc
    have hw : bs[j].isWrite = true := hwr
    have ha : bs[j].addr = bs[i].addr := hloc
    have hji : j < i := by
      rcases Nat.lt_or_ge j.val i.val with e | e
      · exact e
      · have hne : i.val ≠ j.val := fun q => by
          have : i = j := Fin.ext q
          subst this; rw [hr] at hw; exact Bool.false_ne_true hw
        exfalso
        exact hs.no_future_rf (.inl i) (.inl j) (exp_T _) ((R_iffT m0 obs srcf _).2 hr) (exp_T _)
          ((W_iffT m0 obs srcf _).2 hw) (po_T i j (show i.val < j.val by omega))
          (sameLoc_T v _ _ ha.symm) (hsi ▸ hrf)
    rw [lastW_eq_some _ j hw ha i (Nat.le_of_lt i.isLt) hji ?_]
    rintro k hjk hki ⟨hkw, hka⟩
    exact stale k hki hkw hka (by rw [hsi]; exact ⟨hw, hkw, ha.trans hka.symm, hjk⟩)
  | inr a =>
    rw [hsi] at hloc
    have hloc : a = bs[i].addr := hloc
    rw [lastW_eq_none _ i (Nat.le_of_lt i.isLt) ?_]
    · rw [hloc]
    · rintro k hki ⟨hkw, hka⟩
      exact stale k hki hkw hka (by rw [hsi]; exact ⟨rfl, hkw, hloc.trans hka.symm, trivial⟩)

end Thread

/-- List form of pointwise observation equalities. -/
theorem rv_eq_obs_of (x : HwTrace)
    (h : ∀ i : Fin x.bs.length, x.bs[i].isWrite = false → x.obs i = x.bs[i].val) :
    x.bs.map rv = obsList x := by
  apply List.ext_getElem (by simp [obsList])
  intro i h1 h2
  have hi : i < x.bs.length := by simpa using h1
  simp only [List.getElem_map, obsList, List.getElem_ofFn, rv, Fin.getElem_fin]
  by_cases hw : x.bs[i].isWrite = true
  · simp [hw]
  · have hr : x.bs[i].isWrite = false := by simpa using hw
    have := h ⟨i, hi⟩ (by simpa using hr)
    simp only [Fin.getElem_fin] at this
    simp [hr, this]

/-- The `Sequential` version of B3c: a sequential realizing execution of a covered, in-range
bridge trace observes the replay values (list form). -/
theorem obs_eq_replay_seq (v : Variant) (x : HwTrace) (ex : CandidateExec (BEv x.bs))
    (hR : RealizesTrace x ex) (hs : SinglePE.Sequential v ex)
    (hcov : ∀ e ∈ x.log, Covered armCls e) (hrange : ∀ e ∈ x.log, InRange e) :
    x.bs.map rv = obsList x := by
  obtain ⟨srcf, hv, rfl⟩ := hR
  apply rv_eq_obs_of
  intro i hr
  rw [← hv.val i hr, srcf_eq_src_seq v hv hs i hr]
  have h2 := toExec_val armCls x.log x.mem hcov hrange i
  simp only [evVal, hr, Bool.false_eq_true, ite_false] at h2
  exact h2

/-- The observations of a covered, in-range bridge trace are the replay values. This is the
predicate the V2 obligation is discharged with: it is NOT the run-level `UserCycleSCRun` of
`Bridge.ExecRun` (see `b3_userCycleSCRun` in `Export.Core` for that). -/
@[expose] def ObsIsReplay (x : HwTrace) : Prop :=
  (∀ e ∈ x.log, Covered armCls e) → (∀ e ∈ x.log, InRange e) → x.bs.map rv = obsList x

/-- C2's O-B3c (V2) with the predicate `ObsIsReplay`: a sequential realizing execution of a
bridge trace observes the replay values. -/
theorem userSCRun_obligationV2 (v : Variant) :
    Conformance.BridgeTraceUserSCRunObligationV2 v
      (fun tr => ∀ x, tr = toIface x → ObsIsReplay x) := by
  intro tr ex hR hs x htr hcov hrange
  subst htr
  exact obs_eq_replay_seq v x ex (realizesV2_bridge v x ex hR) hs hcov hrange

end IsaWitness.Std.MemModel.Bridge
