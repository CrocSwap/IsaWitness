/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchPair
public import IsaWitness.Release.TwoRun.CycleFetchPairWitness
public import IsaWitness.ModelIface.Step.Export.TwoRunFetchHDE
public import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.CycleFetchPairHDE`: `WalkRegsEqHDE` fetch pairing & non-vacuity witness

Add-only `WalkRegsEqHDE` counterpart of `CycleFetchPair.{sFetchPairAt_walkPair,
sFetchPairAt_discharged_ok_weak, sFetchPairAt_cyclePubE_ok_weak}` for `k ≥ 1` cycle fetches
where all `_EDSCR` bits outside the EL0 walk/fetch read set (`EDSCR.HDE` bit 14 and
`EDSCR.STATUS` bits [5:0] ∈ {1, 2}) may differ freely — in particular `EDSCR.PipeAdv` (bit 25),
`MDCCSR_EL0` overlay bits 30:29, and all other `_EDSCR` bits outside `{14} ∪ [5:0]`.

Includes closed (0 `[StepFacts]`) exports of `cfgAt_eq_of_walkRegsEqHDE`,
`edscr_hde_zero/eq_of_debugOff`, `edscr_nonHalted_of_debugOff`, and
`edscr_nonHalted_eq_of_debugOff`, plus the concrete D2049 non-vacuity witnesses
`walkRegsEqHDE_strictly_weaker_witness` and `sFetchPairAt_walkPairHDE_nonvacuous`.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.Grades
open IsaWitness.Std.Regime IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Closed (0 `[StepFacts]`) `WalkRegsEqHDE` & `Debug.Off` helpers -/

/-- Closed `cfgAt` congruence over `WalkRegsEqHDE` (0 `[StepFacts]`). -/
theorem cfgAt_eq_of_walkRegsEqHDE_closed {s₁ s₂ : State}
    (hw : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs) (va : BitVec 64) :
    cfgAt s₁ va = cfgAt s₂ va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact cfgAt_eq_of_walkRegsEqHDE hw va

/-- Closed `EDSCR.HDE = 0#1` from `Debug.Off` (0 `[StepFacts]`). -/
theorem edscr_hde_zero_of_debugOff_closed {s : State} (h : IsaWitness.Std.Debug.Off s) :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_hde_zero_of_debugOff h

/-- Closed `EDSCR.HDE` equality from `Debug.Off` on both runs (0 `[StepFacts]`). -/
theorem edscr_hde_eq_of_debugOff_closed {s s' : State}
    (h1 : IsaWitness.Std.Debug.Off s) (h2 : IsaWitness.Std.Debug.Off s') :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) =
      _get_EDSCR_Type_HDE (Register._EDSCR.get s'.regs) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_hde_eq_of_debugOff h1 h2

/-- Closed `edscrNonHalted = true` from `Debug.Off` (0 `[StepFacts]`). -/
theorem edscr_nonHalted_of_debugOff_closed {s : State} (h : IsaWitness.Std.Debug.Off s) :
    WalkCongr.edscrNonHalted (Register._EDSCR.get s.regs) = true := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_nonHalted_of_debugOff h

/-- Closed `edscrNonHalted` equality from `Debug.Off` on both runs (0 `[StepFacts]`). -/
theorem edscr_nonHalted_eq_of_debugOff_closed {s s' : State}
    (h1 : IsaWitness.Std.Debug.Off s) (h2 : IsaWitness.Std.Debug.Off s') :
    WalkCongr.edscrNonHalted (Register._EDSCR.get s.regs) =
      WalkCongr.edscrNonHalted (Register._EDSCR.get s'.regs) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact WalkCongr.edscr_nonHalted_eq_of_debugOff h1 h2

/-! ## O11-HDE: `WalkRegsEqHDE` fetch pairing -/

/-- O11-HDE non-vacuous per-step fetch pairing on `SLow S s₁ s₂ ∧ WalkRegsEqHDE s₁.regs s₂.regs`:
weakens `sFetchPairAt_walkPair` so `_EDSCR` need only agree on `EDSCR.HDE` (bit 14) and
`edscrNonHalted` (bits [5:0] ∈ {1, 2}), leaving `EDSCR.PipeAdv` (bit 25) and bits 30:29 free.
Preserves both `SLow S t₁ t₂` and `WalkRegsEqHDE t₁.regs t₂.regs` across `__FetchInstr`. -/
theorem sFetchPairAt_walkPairHDE {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t)
    {s₁ s₂ : State} (hs : SLow S s₁ s₂)
    (hwregs : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      SLow S t₁ t₂ ∧ WalkCongr.WalkRegsEqHDE t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hpcEq : s₁.regs._PC = s₂.regs._PC := by
    have h := congrArg Regs._PC (hs.1.regs (Loc.field ._PC) hpcPub)
    simpa [Loc.copy] using h
  have hf₁ := hfetch s₁ hs.2.1
  have hf₂ := hfetch s₂ hs.2.2
  obtain ⟨acc₁, c₁, pa₁, upd₁, hacc₁, hifetch₁, hreg₁, hI₁, hok₁, hcode₁⟩ := hf₁.inScope
  obtain ⟨acc₂, c₂, _, _, hacc₂, _, _, hI₂, _, _⟩ := hf₂.inScope
  have hcfgEq : c₁ = c₂ := by
    have hwN := WalkCongr.walkRegsEqHDE_fetchInstrRegs hwregs none
    have hce := cfgAt_eq_of_walkRegsEqHDE
      (s₁ := { s₁ with regs := fetchInstrRegs s₁.regs none })
      (s₂ := { s₂ with regs := fetchInstrRegs s₂.regs none }) hwN s₁.regs._PC
    have h1 := hI₁.cfg
    have h2 : cfgAt { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC = some c₂ := by
      rw [hpcEq]; exact hI₂.cfg
    rw [h1, h2] at hce
    exact Option.some.inj hce
  subst hcfgEq
  have hI₂' : InScope { s₂ with regs := fetchInstrRegs s₂.regs none } s₁.regs._PC acc₂ c₁ := by
    rw [hpcEq]; exact hI₂
  have htab : ∀ a ∈ (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, S.lab.pubMem (a + i) :=
    hf₁.tables s₁.regs._PC c₁ fetchAccess hI₁.cfg
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    fetchInstr_pair_weakHDE hpcEq hf₁.aligned hf₁.a64 hf₂.a64 hf₁.legal hf₂.legal hf₁.el0 hf₂.el0
      hf₁.no32 hf₂.no32 hf₁.secValid hf₂.secValid hf₁.nonSecure hf₂.nonSecure
      hf₁.ssOff hf₂.ssOff hacc₁ hacc₂ hreg₁ hf₁.mdeOff hf₁.hdeOff hf₁.tlbOff hf₁.rmeOff
      hwregs hs.1.choice hs.1.occ hs.1.mem htab hifetch₁ hI₁ hI₂' hf₁.lse2On hf₂.lse2On
      hok₁ hcode₁
  have htrEq : translate c₁ (memOf s₂) fetchAccess s₂.regs._PC =
      translate c₁ (memOf s₁) fetchAccess s₁.regs._PC := by
    rw [← hpcEq]
    refine IsaWitness.Std.Translate.readSetLocal c₁ fetchAccess s₁.regs._PC (memOf s₁) (memOf s₂)
      fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hs.1.mem (a + i) (htab a ha i hi)]
  let gp := fetchInstrGp (translate c₁ (memOf s₁) fetchAccess s₁.regs._PC)
  refine ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, ?_, ?_⟩
  · refine ⟨⟨?_, htcs₁.trans (hs.1.choice.trans htcs₂.symm), htocc, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [htregs₁, htregs₂]; exact agree_fetchInstrRegs hs.1.regs gp
    · intro a ha
      rw [htmem₁, htmem₂]
      exact applyUpdate_get?_agree hs.1.mem upd₁ a ha
    · rw [htregs₁]; exact hinvF s₁.regs gp hs.1.inv
    · rw [htregs₂]; exact hinvF s₂.regs gp hs.1.inv'
    · exact hsinvF s₁ t₁ c₁ pa₁ upd₁ hs.2.1 hI₁.cfg hok₁ htregs₁ htmem₁ htcs₁
    · exact hsinvF s₂ t₂ c₁ pa₁ upd₁ hs.2.2 hI₂.cfg (htrEq ▸ hok₁) (htrEq ▸ htregs₂) htmem₂ htcs₂
  · rw [htregs₁, htregs₂]
    exact WalkCongr.walkRegsEqHDE_fetchInstrRegs hwregs gp

/-- O11-HDE `SFetchPairAt` discharge using `WalkRegsEqHDE` instead of `WalkRegsEq`. -/
theorem sFetchPairAt_discharged_ok_weakHDE {S : SLab}
    (hpcPub : Loc.field ._PC ∈ S.lab.pub)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) := by
  intro s₁ s₂ hs
  obtain ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, hev₁, hev₂, hevEq, hslow, _⟩ :=
    sFetchPairAt_walkPairHDE hpcPub hfetch hinvF hsinvF hs (hwregs s₁ s₂ hs)
  unfold SPairAt
  rw [hfi₁, hfi₂]
  exact ⟨⟨rfl, trivial⟩, ⟨es₁, es₂, hev₁, hev₂, hevEq⟩, hslow⟩

/-- Convenience specialization of `sFetchPairAt_discharged_ok_weakHDE` for `cyclePubE`. -/
theorem sFetchPairAt_cyclePubE_ok_weakHDE {S : SLab} (hS : S.lab.pub = cyclePubE)
    (hwregs : ∀ s₁ s₂, SLow S s₁ s₂ → WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs)
    (hfetch : ∀ s, S.sinv s → FetchReady S.lab.pubMem s)
    (hinvF : ∀ r gp, S.lab.inv r → S.lab.inv (fetchInstrRegs r gp))
    (hsinvF : ∀ s t (c : Cfg) pa upd, S.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState → S.sinv t) :
    SFetchPairAt eraseValue S S S (fun _ => True) :=
  sFetchPairAt_discharged_ok_weakHDE (hS ▸ cyclePubE_pc) hwregs hfetch hinvF hsinvF

/-! ## Concrete D2049 non-vacuity witnesses -/

/-- `WalkRegsEqHDE` is strictly weaker than `WalkRegsEq`: flipping `EDSCR.PipeAdv` (bit 25)
on `W11.st.regs` satisfies `WalkRegsEqHDE` while refuting `WalkRegsEq`. -/
theorem walkRegsEqHDE_strictly_weaker_witness :
    ∃ r₁ r₂ : Regs,
      WalkCongr.WalkRegsEqHDE r₁ r₂ ∧ ¬WalkCongr.WalkRegsEq r₁ r₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  let r₀ := Register._EDSCR.set 0#32 IsaWitness.Release.L6.L3A.W11.st.regs
  let r₁ := Register._EDSCR.set (_update_EDSCR_Type_PipeAdv 0#32 0#1) r₀
  let r₂ := Register._EDSCR.set (_update_EDSCR_Type_PipeAdv 0#32 1#1) r₀
  refine ⟨r₁, r₂, ?_, ?_⟩
  · have h1 := WalkCongr.walkRegsEqHDE_set_pipeAdv r₀ 0#1
    have h2 := WalkCongr.walkRegsEqHDE_set_pipeAdv r₀ 1#1
    have heq : Register._EDSCR.set (Register._EDSCR.get r₁) r₂ = r₁ := by
      simp only [r₁, r₂, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ite_true]
      cases r₀; congr 1; funext k; simp only [RegMap.set]; split <;> rfl
    exact ⟨by rw [heq]; exact WalkCongr.walkRegsEq_refl r₁,
      by change _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv 0#32 0#1) =
            _get_EDSCR_Type_HDE (_update_EDSCR_Type_PipeAdv 0#32 1#1); decide,
      by change WalkCongr.edscrNonHalted (_update_EDSCR_Type_PipeAdv 0#32 0#1) =
            WalkCongr.edscrNonHalted (_update_EDSCR_Type_PipeAdv 0#32 1#1); decide⟩
  · intro hwe
    have h32 := hwe.b32 ._EDSCR (by decide)
    have hbit : _get_EDSCR_Type_PipeAdv (r₁.bank_BitVec_32 ._EDSCR) =
        _get_EDSCR_Type_PipeAdv (r₂.bank_BitVec_32 ._EDSCR) := congrArg _get_EDSCR_Type_PipeAdv h32
    have h0 : _get_EDSCR_Type_PipeAdv (r₁.bank_BitVec_32 ._EDSCR) = 0#1 := by decide
    have h1 : _get_EDSCR_Type_PipeAdv (r₂.bank_BitVec_32 ._EDSCR) = 1#1 := by decide
    rw [h0, h1] at hbit
    exact absurd hbit (by decide)

/-- Non-vacuity witness for `sFetchPairAt_walkPairHDE`: concrete EL2&0 `w11FetchLab` state pair
where `s₁` and `s₂` differ in secret `_Z[0]`, satisfy `SLow w11FetchLab s₁ s₂` and
`WalkRegsEqHDE s₁.regs s₂.regs`, and produce concrete paired `__FetchInstr` transitions. -/
theorem sFetchPairAt_walkPairHDE_nonvacuous :
    ∃ (s₁ s₂ : State), s₁.regs ≠ s₂.regs ∧ SLow w11FetchLab s₁ s₂ ∧
      WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs ∧
      ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
        (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
        (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
        t₁.events.toList = s₁.events.toList ++ es₁ ∧
        t₂.events.toList = s₂.events.toList ++ es₂ ∧
        es₁.map eraseValue = es₂.map eraseValue ∧
        SLow w11FetchLab t₁ t₂ ∧ WalkCongr.WalkRegsEqHDE t₁.regs t₂.regs := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨s₁, s₂, hne, hslow⟩ := w11FetchLab_distinct
  have hw : WalkCongr.WalkRegsEqHDE s₁.regs s₂.regs := by
    obtain ⟨_, _, z₁, hr₁⟩ := hslow.2.1
    obtain ⟨_, _, z₂, hr₂⟩ := hslow.2.2
    refine WalkCongr.walkRegsEqHDE_of_walkRegsEq ?_
    rw [hr₁, hr₂]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hsinvF : ∀ s t (c : Cfg) pa upd, w11FetchLab.sinv s →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → t.choiceState = s.choiceState →
      w11FetchLab.sinv t := by
    intro s t c pa upd hs hcfg hok htregs htmem htcs
    have hfr := w11FetchLab_fetchReady s hs
    obtain ⟨acc, c', pa', upd', hacc, hif, hreg, hI, hok', hcode⟩ := hfr.inScope
    have hcEq : c' = c := Option.some.inj (hI.cfg.symm.trans hcfg)
    subst hcEq
    have hpairEq : (pa', upd') = (pa, upd) := Option.some.inj (hok'.symm.trans hok)
    cases hpairEq
    have htab : ∀ a ∈ (translate c' (memOf s) fetchAccess s.regs._PC).reads,
        ∀ i < 8, w11FetchLab.lab.pubMem (a + i) := fun _ _ _ _ => trivial
    obtain ⟨w, t', _, _, _, hrun, _, _, _, _, ht'regs, _, ht'cs, _, _, ht'mem, _⟩ :=
      fetchInstr_pair_weakHDE rfl hfr.aligned hfr.a64 hfr.a64 hfr.legal hfr.legal hfr.el0 hfr.el0
        hfr.no32 hfr.no32 hfr.secValid hfr.secValid hfr.nonSecure hfr.nonSecure hfr.ssOff
        hfr.ssOff hacc hacc hreg hfr.mdeOff hfr.hdeOff hfr.tlbOff hfr.rmeOff
        (WalkCongr.walkRegsEqHDE_refl s.regs) rfl rfl (fun _ _ => rfl) htab hif hI hI
        hfr.lse2On hfr.lse2On hok' hcode
    have hself : SLow w11FetchLab s s :=
      ⟨⟨fun l _ => LocAlg.copy_self l s.regs, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, hs, hs⟩
    have hdis := sFetchPairAt_w11_discharged s s hself
    unfold SPairAt at hdis
    rw [hrun] at hdis
    obtain ⟨hmem', hcs', z', hregs'⟩ := hdis.2.2.2.1
    exact ⟨htmem.trans (ht'mem.symm.trans hmem'), htcs.trans (ht'cs.symm.trans hcs'), z',
      htregs.trans (ht'regs.symm.trans hregs')⟩
  obtain ⟨w, t₁, t₂, es₁, es₂, h1, h2, he1, he2, heq, htslow, htw⟩ :=
    sFetchPairAt_walkPairHDE (S := w11FetchLab) cyclePubE_pc
      w11FetchLab_fetchReady (fun _ _ _ => trivial) hsinvF hslow hw
  exact ⟨s₁, s₂, hne, hslow, hw, w, t₁, t₂, es₁, es₂, h1, h2, he1, he2, heq, htslow, htw⟩

end IsaWitness.Release.TwoRun
