/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Theorems

/-!
# T2: DRF-SC and Local DRF Meta-Theorems (L1 Axiomatic Memory Model)

Proves **Local DRF (`local_drf`)** and **Global DRF-SC (`drf_sc`)** directly
from `Cat.Consistent` (Armv8/v9 EL0 `aarch64.cat`, no Mathlib, zero `sorry`):

- Synchronization (`syncEdge`): external reads-from from an explicit Release
  write (`Exp & W & L`) to an explicit Acquire / AcquirePC read
  (`Exp & R & (A | Q)`).
- Happens-before (`hb`): `(poExpM | syncEdge)+`, extended with init-before-PE
  (`hbInit`).
- Every cross-thread `hb` path (equivalently every `hb` path using at least one
  `syncEdge`) implies `Cat.ob v ex` via `bob` (`[Exp & M]; po; [Exp & W & L]`,
  `[Exp & R & (A | Q)]; po; [Exp & M]`) and `expObs` (`rfe`).
- **Local DRF (`local_drf`)**: on any `locRel`-closed event predicate `P`
  free of data races (`DataRaceFreeAt v ex P`), every `rf`, `co`, and `fr` edge
  between `P`-events is contained in `hbInit ex`.
- **Global DRF-SC (`drf_sc`)**: every `DataRaceFree` consistent multi-PE EL0
  execution is `SequentiallyConsistent` (`Acyclic (poExpM | rf | co | fr)` and
  every read has an `rf` source).

Scope notes (per Reviewer-2):
- `DataRaceFree` treats synchronization accesses themselves as conflicting
  (narrower than C11 / Arm competing-access DRF; sound, stronger hypothesis).
- `drf_sc` is a **per-execution** theorem (`Cat.Consistent ∧ DataRaceFree →
  SequentiallyConsistent`), not program-level DRF-SC.
- `MultiPEExec.locRel_trans` excludes general mixed-size partial overlaps;
  `no_tag` and `all_exp_m` restrict to non-MTE explicit EL0 accesses.
-/
namespace IsaWitness.Std.MemModel.DRFSC

set_option autoImplicit false
@[expose] public section

variable {E : Type} (v : Variant) (ex : CandidateExec E)

/-- Non-init events belong to some PE (`tid.isSome`). -/
def isPE (e : E) : Prop := (ex.ev e).tid.isSome = true

/-- Init events have `tid = none` (`IW`). -/
def isInit (e : E) : Prop := (ex.ev e).tid = none

/-- Program order restricted to explicit memory events (`[Exp & M]; po; [Exp & M]`). -/
def poExpM : Rel E := fun a b =>
  ex.Exp a ∧ ex.M a ∧ ex.Exp b ∧ ex.M b ∧ ex.po a b

/-- Release-Acquire / AcquirePC synchronization edge (`[Exp & W & L]; rfe; [Exp & R & (A | Q)]`).
-/
def syncEdge : Rel E := fun w r =>
  ex.Exp w ∧ ex.W w ∧ ex.L w ∧
  ex.Exp r ∧ ex.R r ∧ (ex.A r ∨ ex.Q r) ∧
  ex.rf w r ∧ ex.extRel w r

/-- Happens-before on PE explicit memory events: `(poExpM | syncEdge)+`. -/
def hb : Rel E := rPlus (rUnion (poExpM ex) (syncEdge ex))

/-- Happens-before extended with init writes ordered before all PE events. -/
def hbInit : Rel E := fun a b =>
  (isInit ex a ∧ isPE ex b) ∨ (isPE ex a ∧ isPE ex b ∧ hb ex a b)

/-- Two distinct explicit memory events conflict if they access the same location
    and at least one is a write. -/
def Conflicting (a b : E) : Prop :=
  ex.Exp a ∧ ex.M a ∧ ex.Exp b ∧ ex.M b ∧
  a ≠ b ∧ Cat.sameLoc v ex a b ∧ (ex.W a ∨ ex.W b)

/-- Local data-race freedom on an event predicate `P`: all conflicting external
    PE accesses in `P` are ordered by `hb`. -/
def DataRaceFreeAt (P : E → Prop) : Prop :=
  ∀ a b, P a → P b → isPE ex a → isPE ex b →
    Conflicting v ex a b → ex.extRel a b →
    hb ex a b ∨ hb ex b a

/-- Global data-race freedom: all conflicting external PE accesses are `hb`-ordered. -/
def DataRaceFree : Prop := DataRaceFreeAt v ex (fun _ => True)

/-- One-step sequential-consistency relation (`poExpM | rf | co | fr`). -/
def scStep : Rel E :=
  rUnion (poExpM ex) (rUnion ex.rf (rUnion ex.co ex.fr))

/-- Sequential consistency: `poExpM | rf | co | fr` is acyclic and every read
    has a write source (`rf`-total). -/
def SequentiallyConsistent : Prop :=
  Acyclic (scStep ex) ∧ ∀ r, ex.R r → ∃ w, ex.rf w r

/-- Structural characterization of a multi-PE EL0 execution. -/
structure MultiPEExec where
  po_int : ∀ a b, ex.po a b → ex.intRel a b
  po_irrefl : Irreflexive ex.po
  po_trans : Transitive ex.po
  po_total_int : ∀ a b, ex.intRel a b →
    ex.Exp a → ex.M a → ex.Exp b → ex.M b → a ≠ b →
    ex.po a b ∨ ex.po b a
  init_co_min : ∀ a b, ex.co a b → isPE ex b
  read_pe : ∀ r, ex.R r → isPE ex r
  all_exp_m : ∀ a, ex.M a → ex.Exp a
  no_tag : ∀ a, ¬ ex.Tag a
  locRel_trans : ∀ a b c, ex.locRel v a b → ex.locRel v b c → ex.locRel v a c
  rf_total : ∀ r, ex.R r → ∃ w, ex.rf w r
  rf_val : ∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val

/-! ## Basic helpers -/

/-- Non-mixed `locRel` (`sameExactLoc`) is transitive. -/
theorem locRel_trans_nonMixed (hm : v.mixed = false) {a b c : E}
    (h1 : ex.locRel v a b) (h2 : ex.locRel v b c) : ex.locRel v a c := by
  simp only [CandidateExec.locRel, hm, Bool.false_eq_true, ↓reduceIte,
    Event.sameExactLoc] at h1 h2 ⊢
  cases ha : (ex.ev a).loc <;> cases hb : (ex.ev b).loc <;> cases hc : (ex.ev c).loc <;>
    simp_all

private theorem isPE_or_isInit (a : E) : isPE ex a ∨ isInit ex a := by
  unfold isPE isInit
  cases (ex.ev a).tid with
  | none => exact Or.inr rfl
  | some _ => exact Or.inl rfl

private theorem not_isPE_and_isInit {a : E} (hp : isPE ex a) (hi : isInit ex a) : False := by
  unfold isPE at hp
  unfold isInit at hi
  rw [hi] at hp
  exact Bool.false_ne_true hp

private theorem isPE_of_intRel {a b : E} (h : ex.intRel a b) : isPE ex a ∧ isPE ex b := by
  unfold CandidateExec.intRel at h
  unfold isPE
  exact ⟨h.1, by rw [← h.2]; exact h.1⟩

private theorem m_of_r {a : E} (h : ex.R a) : ex.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inl h

private theorem m_of_w {a : E} (h : ex.W a) : ex.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inr h

private theorem not_r_and_w {a : E} (hr : ex.R a) (hw : ex.W a) : False := by
  simp only [CandidateExec.R, CandidateExec.W, CandidateExec.setOf,
    Event.isR, Event.isW] at hr hw
  cases hk : (ex.ev a).kind <;> simp [hk] at hr hw

private theorem locRel_symm {a b : E} (h : ex.locRel v a b) : ex.locRel v b a := by
  cases hm : v.mixed <;> simp [CandidateExec.locRel, hm] at h ⊢
  · simp [Event.sameExactLoc] at h ⊢
    cases h1 : (ex.ev a).loc <;> cases h2 : (ex.ev b).loc <;> simp_all
  · simp [Event.overlapsLoc] at h ⊢
    cases h1 : (ex.ev a).loc <;> cases h2 : (ex.ev b).loc <;> simp_all

private theorem sameLoc_of_locRel (hmp : MultiPEExec v ex) {a b : E}
    (ha : ex.M a) (hb : ex.M b) (hloc : ex.locRel v a b) :
    Cat.sameLoc v ex a b :=
  Or.inl ⟨b, ⟨a, ⟨rfl, ⟨Or.inl (Or.inl ha), fun h => hmp.no_tag a h.1⟩⟩, hloc⟩,
    ⟨rfl, ⟨Or.inl (Or.inl hb), fun h => hmp.no_tag b h.1⟩⟩⟩

private theorem sameLoc_symm (hmp : MultiPEExec v ex) {a b : E}
    (h : Cat.sameLoc v ex a b) : Cat.sameLoc v ex b a := by
  rcases h with ⟨y, ⟨x, ⟨hx, hxa⟩, hloc⟩, ⟨hy, hyb⟩⟩ | ⟨y, ⟨x, ⟨hx, hxa⟩, _⟩, _⟩
  · subst x; subst y
    exact Or.inl ⟨a, ⟨b, ⟨rfl, hyb⟩, locRel_symm v ex hloc⟩, ⟨rfl, hxa⟩⟩
  · subst x; exact False.elim (hmp.no_tag a hxa.1)

/-! ## `ob` inclusions for `bob` and `obs` -/

private theorem ob_of_bob {a b : E} (h : Cat.bob ex a b) : Cat.ob v ex a b :=
  Theorems.ob_of_hwReqs
    (Or.inl (TransGen.single (Or.inl (TransGen.single (Or.inr (Or.inr (Or.inr h)))))))

private theorem bob_po_rel {a w : E}
    (ha : ex.Exp a ∧ ex.M a) (hw : ex.Exp w ∧ ex.W w ∧ ex.L w)
    (hpo : ex.po a w) : Cat.bob ex a w := by
  refine Or.inr (Or.inr (Or.inr ?_))
  exact ⟨w, ⟨a, ⟨rfl, Or.inl ha⟩, hpo⟩, ⟨rfl, ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩⟩⟩

private theorem bob_acq_po {r b : E}
    (hr : ex.Exp r ∧ ex.R r ∧ (ex.A r ∨ ex.Q r)) (hb : ex.Exp b ∧ ex.M b)
    (hpo : ex.po r b) : Cat.bob ex r b := by
  refine Or.inr (Or.inr (Or.inl ?_))
  have hAQ : ((ex.Exp r ∧ ex.R r) ∧ ex.A r) ∨ ((ex.Exp r ∧ ex.R r) ∧ ex.Q r) := by
    rcases hr.2.2 with hA | hQ
    · exact Or.inl ⟨⟨hr.1, hr.2.1⟩, hA⟩
    · exact Or.inr ⟨⟨hr.1, hr.2.1⟩, hQ⟩
  exact ⟨b, ⟨r, ⟨rfl, hAQ⟩, hpo⟩, ⟨rfl, Or.inl hb⟩⟩

private theorem ob_of_rfe {w r : E}
    (hw : ex.Exp w ∧ ex.M w) (hr : ex.Exp r ∧ ex.M r)
    (hrf : ex.rf w r) (hext : ex.extRel w r) : Cat.ob v ex w r := by
  apply Theorems.ob_of_obs
  exact Or.inl ⟨r, Or.inl ⟨r, ⟨w, ⟨rfl, hw⟩, ⟨hrf, hext⟩⟩, ⟨rfl, hr⟩⟩, Or.inr rfl⟩

private theorem ob_of_cae {a b : E}
    (ha : ex.Exp a ∧ ex.M a) (hb : ex.Exp b ∧ ex.M b)
    (hca : ex.ca a b) (hext : ex.extRel a b) : Cat.ob v ex a b := by
  apply Theorems.ob_of_obs
  exact Or.inl ⟨b, Or.inr ⟨b, ⟨a, ⟨rfl, ha⟩, ⟨hca, hext⟩⟩, ⟨rfl, hb⟩⟩, Or.inr rfl⟩

/-! ## Decomposition of `hb` into `poExpM` vs synchronized (`ob`) segments -/

/-- A single synchronized happens-before segment: `poExpM? ; syncEdge ; poExpM?`. -/
private def syncSeg (a b : E) : Prop :=
  ∃ w r, (a = w ∨ poExpM ex a w) ∧ syncEdge ex w r ∧ (r = b ∨ poExpM ex r b)

private theorem syncSeg_imp_ob {a b : E} (h : syncSeg ex a b) : Cat.ob v ex a b := by
  rcases h with ⟨w, r, haw, hsync, hrb⟩
  have hwM : ex.Exp w ∧ ex.M w := ⟨hsync.1, m_of_w ex hsync.2.1⟩
  have hrM : ex.Exp r ∧ ex.M r := ⟨hsync.2.2.2.1, m_of_r ex hsync.2.2.2.2.1⟩
  have hobWR : Cat.ob v ex w r :=
    ob_of_rfe v ex hwM hrM hsync.2.2.2.2.2.2.1 hsync.2.2.2.2.2.2.2
  have hobAR : Cat.ob v ex a r := by
    rcases haw with rfl | hpo
    · exact hobWR
    · exact Theorems.ob_trans
        (ob_of_bob v ex (bob_po_rel ex ⟨hpo.1, hpo.2.1⟩ ⟨hsync.1, hsync.2.1, hsync.2.2.1⟩
          hpo.2.2.2.2))
        hobWR
  rcases hrb with rfl | hpo
  · exact hobAR
  · exact Theorems.ob_trans hobAR
      (ob_of_bob v ex (bob_acq_po ex ⟨hsync.2.2.2.1, hsync.2.2.2.2.1, hsync.2.2.2.2.2.1⟩
        ⟨hpo.2.2.1, hpo.2.2.2.1⟩ hpo.2.2.2.2))

private theorem rPlus_syncSeg_imp_ob {a b : E} (h : rPlus (syncSeg ex) a b) : Cat.ob v ex a b := by
  induction h with
  | single hseg => exact syncSeg_imp_ob v ex hseg
  | tail _ hseg ih => exact Theorems.ob_trans ih (syncSeg_imp_ob v ex hseg)

private theorem poExpM_trans (hmp : MultiPEExec v ex) {a b c : E}
    (h1 : poExpM ex a b) (h2 : poExpM ex b c) : poExpM ex a c :=
  ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2.1, hmp.po_trans a b c h1.2.2.2.2 h2.2.2.2.2⟩

private theorem rPlus_syncSeg_append_po (hmp : MultiPEExec v ex) {a b c : E}
    (h : rPlus (syncSeg ex) a b) (hpo : poExpM ex b c) : rPlus (syncSeg ex) a c := by
  cases h with
  | single hseg =>
    rcases hseg with ⟨w, r, haw, hsync, hrb⟩
    refine TransGen.single ⟨w, r, haw, hsync, ?_⟩
    rcases hrb with rfl | hpo'
    · exact Or.inr hpo
    · exact Or.inr (poExpM_trans v ex hmp hpo' hpo)
  | tail hprev hseg =>
    rcases hseg with ⟨w, r, haw, hsync, hrb⟩
    refine TransGen.tail hprev ⟨w, r, haw, hsync, ?_⟩
    rcases hrb with rfl | hpo'
    · exact Or.inr hpo
    · exact Or.inr (poExpM_trans v ex hmp hpo' hpo)

/-- Every `hb` edge is either intra-thread `poExpM` or a chain of synchronized
    segments (hence in `Cat.ob`). -/
private theorem hb_decomp (hmp : MultiPEExec v ex) {a b : E} (h : hb ex a b) :
    poExpM ex a b ∨ rPlus (syncSeg ex) a b := by
  induction h with
  | single hstep =>
    rcases hstep with hpo | hsync
    · exact Or.inl hpo
    · exact Or.inr (TransGen.single ⟨_, _, Or.inl rfl, hsync, Or.inl rfl⟩)
  | tail _ hstep ih =>
    rcases ih with hpo1 | hseg1
    · rcases hstep with hpo2 | hsync2
      · exact Or.inl (poExpM_trans v ex hmp hpo1 hpo2)
      · exact Or.inr (TransGen.single ⟨_, _, Or.inr hpo1, hsync2, Or.inl rfl⟩)
    · rcases hstep with hpo2 | hsync2
      · exact Or.inr (rPlus_syncSeg_append_po v ex hmp hseg1 hpo2)
      · exact Or.inr (TransGen.tail hseg1 ⟨_, _, Or.inl rfl, hsync2, Or.inl rfl⟩)

/-- Cross-thread `hb` always implies `Cat.ob`. -/
theorem hb_ext_imp_ob (hmp : MultiPEExec v ex) {a b : E}
    (hhb : hb ex a b) (hext : ex.extRel a b) : Cat.ob v ex a b := by
  rcases hb_decomp v ex hmp hhb with hpo | hseg
  · exact False.elim (hext (hmp.po_int _ _ hpo.2.2.2.2))
  · exact rPlus_syncSeg_imp_ob v ex hseg

/-- `hb` is irreflexive under `Cat.Consistent`. -/
theorem hb_irrefl (hmp : MultiPEExec v ex) (hc : Cat.Consistent v ex) :
    Irreflexive (hb ex) := by
  intro a h
  rcases hb_decomp v ex hmp h with hpo | hseg
  · exact hmp.po_irrefl a hpo.2.2.2.2
  · exact hc.external a (rPlus_syncSeg_imp_ob v ex hseg)

/-- `hbInit` is irreflexive under `Cat.Consistent`. -/
theorem hbInit_irrefl (hmp : MultiPEExec v ex) (hc : Cat.Consistent v ex) :
    Irreflexive (hbInit ex) := by
  intro a h
  rcases h with ⟨hi, hp⟩ | ⟨_, _, hhb⟩
  · exact not_isPE_and_isInit ex hp hi
  · exact hb_irrefl v ex hmp hc a hhb

/-- `hbInit` is transitive. -/
theorem hbInit_trans : Transitive (hbInit ex) := by
  intro a b c h1 h2
  rcases h1 with ⟨hia, hpb⟩ | ⟨hpa, hpb, hhb1⟩
  · rcases h2 with ⟨hib, _⟩ | ⟨_, hpc, _⟩
    · exact False.elim (not_isPE_and_isInit ex hpb hib)
    · exact Or.inl ⟨hia, hpc⟩
  · rcases h2 with ⟨hib, _⟩ | ⟨_, hpc, hhb2⟩
    · exact False.elim (not_isPE_and_isInit ex hpb hib)
    · exact Or.inr ⟨hpa, hpc, TransGen.trans hhb1 hhb2⟩

/-! ## Local DRF (`local_drf`) -/

/-- Local DRF for `rf`: under `DataRaceFreeAt v ex P`, every `rf w r` between
    `P`-events is ordered by `hbInit`. -/
theorem local_drf_rf (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : DataRaceFreeAt v ex P)
    {w r : E} (hpw : P w) (hpr : P r) (hrf : ex.rf w r) :
    hbInit ex w r := by
  have ⟨hwW, hrR, hloc⟩ := hwf.rf_type w r hrf
  have hrPE : isPE ex r := hmp.read_pe r hrR
  rcases isPE_or_isInit ex w with hwPE | hwInit
  · refine Or.inr ⟨hwPE, hrPE, ?_⟩
    have hwM : ex.M w := m_of_w ex hwW
    have hrM : ex.M r := m_of_r ex hrR
    have hwE : ex.Exp w := hmp.all_exp_m w hwM
    have hrE : ex.Exp r := hmp.all_exp_m r hrM
    have hne : w ≠ r := fun h => not_r_and_w ex (h ▸ hrR) hwW
    have hsame : Cat.sameLoc v ex w r := sameLoc_of_locRel v ex hmp hwM hrM hloc
    by_cases hint : ex.intRel w r
    · rcases hmp.po_total_int w r hint hwE hwM hrE hrM hne with hpo | hpo
      · exact TransGen.single (Or.inl ⟨hwE, hwM, hrE, hrM, hpo⟩)
      · exact False.elim (Theorems.coherence_rw hc ⟨hrE, hrR⟩ ⟨hwE, hwW⟩ hpo
          (sameLoc_symm v ex hmp hsame) hrf)
    · have hext : ex.extRel w r := hint
      have hconf : Conflicting v ex w r := ⟨hwE, hwM, hrE, hrM, hne, hsame, Or.inl hwW⟩
      rcases hdrf w r hpw hpr hwPE hrPE hconf hext with hwr | hrw
      · exact hwr
      · have hextRW : ex.extRel r w := fun h =>
          hext ⟨by rw [← h.2]; exact h.1, h.2.symm⟩
        have hobRW := hb_ext_imp_ob v ex hmp hrw hextRW
        have hobWR := ob_of_rfe v ex ⟨hwE, hwM⟩ ⟨hrE, hrM⟩ hrf hext
        exact False.elim (Theorems.ob_asymm hc hobWR hobRW)
  · exact Or.inl ⟨hwInit, hrPE⟩

/-- Local DRF for `co`: under `DataRaceFreeAt v ex P`, every `co w₁ w₂` between
    `P`-events is ordered by `hbInit`. -/
theorem local_drf_co (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : DataRaceFreeAt v ex P)
    {w₁ w₂ : E} (hp1 : P w₁) (hp2 : P w₂) (hco : ex.co w₁ w₂) :
    hbInit ex w₁ w₂ := by
  have ⟨hw1, hw2, hloc⟩ := hwf.co_loc w₁ w₂ hco
  have hpe2 : isPE ex w₂ := hmp.init_co_min w₁ w₂ hco
  rcases isPE_or_isInit ex w₁ with hpe1 | hinit1
  · refine Or.inr ⟨hpe1, hpe2, ?_⟩
    have hm1 : ex.M w₁ := m_of_w ex hw1
    have hm2 : ex.M w₂ := m_of_w ex hw2
    have he1 : ex.Exp w₁ := hmp.all_exp_m w₁ hm1
    have he2 : ex.Exp w₂ := hmp.all_exp_m w₂ hm2
    have hne : w₁ ≠ w₂ := fun h => hwf.co_irrefl w₁ (h ▸ hco)
    have hsame : Cat.sameLoc v ex w₁ w₂ := sameLoc_of_locRel v ex hmp hm1 hm2 hloc
    by_cases hint : ex.intRel w₁ w₂
    · rcases hmp.po_total_int w₁ w₂ hint he1 hm1 he2 hm2 hne with hpo | hpo
      · exact TransGen.single (Or.inl ⟨he1, hm1, he2, hm2, hpo⟩)
      · exact False.elim (Theorems.coherence_ww hc ⟨he2, hw2⟩ ⟨he1, hw1⟩ hpo
          (sameLoc_symm v ex hmp hsame) hco)
    · have hext : ex.extRel w₁ w₂ := hint
      have hconf : Conflicting v ex w₁ w₂ := ⟨he1, hm1, he2, hm2, hne, hsame, Or.inl hw1⟩
      rcases hdrf w₁ w₂ hp1 hp2 hpe1 hpe2 hconf hext with h12 | h21
      · exact h12
      · have hext21 : ex.extRel w₂ w₁ := fun h =>
          hext ⟨by rw [← h.2]; exact h.1, h.2.symm⟩
        have hob21 := hb_ext_imp_ob v ex hmp h21 hext21
        have hob12 := ob_of_cae v ex ⟨he1, hm1⟩ ⟨he2, hm2⟩ (Or.inr hco) hext
        exact False.elim (Theorems.ob_asymm hc hob12 hob21)
  · exact Or.inl ⟨hinit1, hpe2⟩

/-- Local DRF for `fr`: under `DataRaceFreeAt v ex P`, every `fr r w` between
    `P`-events is ordered by `hbInit`. -/
theorem local_drf_fr (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : DataRaceFreeAt v ex P)
    {r w : E} (hpr : P r) (hpw : P w) (hfr : ex.fr r w) :
    hbInit ex r w := by
  rcases hfr with ⟨w', hrf, hco⟩
  have ⟨_, hrR, hloc1⟩ := hwf.rf_type w' r hrf
  have ⟨_, hwW, hloc2⟩ := hwf.co_loc w' w hco
  have hrPE : isPE ex r := hmp.read_pe r hrR
  have hwPE : isPE ex w := hmp.init_co_min w' w hco
  refine Or.inr ⟨hrPE, hwPE, ?_⟩
  have hrM : ex.M r := m_of_r ex hrR
  have hwM : ex.M w := m_of_w ex hwW
  have hrE : ex.Exp r := hmp.all_exp_m r hrM
  have hwE : ex.Exp w := hmp.all_exp_m w hwM
  have hne : r ≠ w := fun h => not_r_and_w ex hrR (h ▸ hwW)
  have hlocRW : ex.locRel v r w := hmp.locRel_trans r w' w (locRel_symm v ex hloc1) hloc2
  have hsame : Cat.sameLoc v ex r w := sameLoc_of_locRel v ex hmp hrM hwM hlocRW
  by_cases hint : ex.intRel r w
  · rcases hmp.po_total_int r w hint hrE hrM hwE hwM hne with hpo | hpo
    · exact TransGen.single (Or.inl ⟨hrE, hrM, hwE, hwM, hpo⟩)
    · exact False.elim (Theorems.coherence_wr hc ⟨hwE, hwW⟩ ⟨hrE, hrR⟩ hpo
        (sameLoc_symm v ex hmp hsame) hrf hco)
  · have hext : ex.extRel r w := hint
    have hconf : Conflicting v ex r w := ⟨hrE, hrM, hwE, hwM, hne, hsame, Or.inr hwW⟩
    rcases hdrf r w hpr hpw hrPE hwPE hconf hext with hrw | hwr
    · exact hrw
    · have hextWR : ex.extRel w r := fun h =>
        hext ⟨by rw [← h.2]; exact h.1, h.2.symm⟩
      have hobWR := hb_ext_imp_ob v ex hmp hwr hextWR
      have hobRW := ob_of_cae v ex ⟨hrE, hrM⟩ ⟨hwE, hwM⟩ (Or.inl ⟨w', hrf, hco⟩) hext
      exact False.elim (Theorems.ob_asymm hc hobRW hobWR)

/-- **Local DRF**: on any event predicate `P` free of data races, all `rf`, `co`,
    and `fr` edges between `P`-events are contained in `hbInit ex`. -/
theorem local_drf (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : DataRaceFreeAt v ex P) :
    (∀ w r, P w → P r → ex.rf w r → hbInit ex w r) ∧
    (∀ w₁ w₂, P w₁ → P w₂ → ex.co w₁ w₂ → hbInit ex w₁ w₂) ∧
    (∀ r w, P r → P w → ex.fr r w → hbInit ex r w) :=
  ⟨fun _ _ hw hr h => local_drf_rf v ex hmp hwf hc hdrf hw hr h,
   fun _ _ h1 h2 h => local_drf_co v ex hmp hwf hc hdrf h1 h2 h,
   fun _ _ hr hw h => local_drf_fr v ex hmp hwf hc hdrf hr hw h⟩

/-! ## Global DRF-SC (`drf_sc`) -/

/-- Under `DataRaceFree`, every step of `poExpM | rf | co | fr` is in `hbInit`. -/
theorem scStep_sub_hbInit (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) (hdrf : DataRaceFree v ex) :
    Included (scStep ex) (hbInit ex) := by
  intro a b h
  rcases h with hpo | (hrf | (hco | hfr))
  · have ⟨hpa, hpb⟩ := isPE_of_intRel ex (hmp.po_int a b hpo.2.2.2.2)
    exact Or.inr ⟨hpa, hpb, TransGen.single (Or.inl hpo)⟩
  · exact local_drf_rf v ex hmp hwf hc hdrf trivial trivial hrf
  · exact local_drf_co v ex hmp hwf hc hdrf trivial trivial hco
  · exact local_drf_fr v ex hmp hwf hc hdrf trivial trivial hfr

private theorem rPlus_hbInit_imp_hbInit {x y : E} (h : rPlus (hbInit ex) x y) :
    hbInit ex x y := by
  induction h with
  | single hxy => exact hxy
  | tail _ hbc ih => exact hbInit_trans ex _ _ _ ih hbc

/-- **T2 (DRF-SC)**: Every `Cat.Consistent` multi-PE EL0 execution that is
    `DataRaceFree` is `SequentiallyConsistent` (`Acyclic (poExpM | rf | co | fr)`). -/
theorem drf_sc (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) (hdrf : DataRaceFree v ex) :
    SequentiallyConsistent ex := by
  refine ⟨?_, hmp.rf_total⟩
  intro a hcyc
  have hsub := scStep_sub_hbInit v ex hmp hwf hc hdrf
  have htr : rPlus (hbInit ex) a a := TransGen.mono hsub hcyc
  have hhb : hbInit ex a a := rPlus_hbInit_imp_hbInit ex htr
  exact hbInit_irrefl v ex hmp hc a hhb

end
end IsaWitness.Std.MemModel.DRFSC
