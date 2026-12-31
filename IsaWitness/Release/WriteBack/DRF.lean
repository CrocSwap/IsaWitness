/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Order
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack.Wide
open DRFSC
variable {E : Type} (v : Variant) (ex : CandidateExec E)

def hbInitW : Rel E := fun a b =>
  (isInit ex a ∧ isPE ex b) ∨ (isPE ex a ∧ isPE ex b ∧ hbW v ex a b)

def Global : Prop := RaceFreeW v ex (fun _ => True)

theorem irrefl (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v) (hc : Cat.Consistent v ex) :
    Irreflexive (hbW v ex) := by
  intro a h
  rcases classify hmp hwf h with p | o
  · exact hmp.po_irrefl a p.2.2.2.2
  · exact hc.external a o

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

/-- `hbInitW` is irreflexive under `Cat.Consistent`. -/
theorem hbInit_irrefl (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v) (hc : Cat.Consistent v ex) :
    Irreflexive (hbInitW v ex) := by
  intro a h
  rcases h with ⟨hi, hp⟩ | ⟨_, _, hhb⟩
  · exact not_isPE_and_isInit ex hp hi
  · exact irrefl v ex hmp hwf hc a hhb

/-- `hbInitW` is transitive. -/
theorem hbInit_trans : Transitive (hbInitW v ex) := by
  intro a b c h1 h2
  rcases h1 with ⟨hia, hpb⟩ | ⟨hpa, hpb, hhb1⟩
  · rcases h2 with ⟨hib, _⟩ | ⟨_, hpc, _⟩
    · exact False.elim (not_isPE_and_isInit ex hpb hib)
    · exact Or.inl ⟨hia, hpc⟩
  · rcases h2 with ⟨hib, _⟩ | ⟨_, hpc, hhb2⟩
    · exact False.elim (not_isPE_and_isInit ex hpb hib)
    · exact Or.inr ⟨hpa, hpc, TransGen.trans hhb1 hhb2⟩

/-! ## Local DRF (`local_drf`) -/

/-- Local DRF for `rf`: under `RaceFreeW v ex P`, every `rf w r` between
    `P`-events is ordered by `hbInitW`. -/
theorem local_drf_rf (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : RaceFreeW v ex P)
    {w r : E} (hpw : P w) (hpr : P r) (hrf : ex.rf w r) :
    hbInitW v ex w r := by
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
        have hobRW := hbW_ext_imp_ob hmp hwf hrw hextRW
        have hobWR := ob_of_rfe v ex ⟨hwE, hwM⟩ ⟨hrE, hrM⟩ hrf hext
        exact False.elim (Theorems.ob_asymm hc hobWR hobRW)
  · exact Or.inl ⟨hwInit, hrPE⟩

/-- Local DRF for `co`: under `RaceFreeW v ex P`, every `co w₁ w₂` between
    `P`-events is ordered by `hbInitW`. -/
theorem local_drf_co (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : RaceFreeW v ex P)
    {w₁ w₂ : E} (hp1 : P w₁) (hp2 : P w₂) (hco : ex.co w₁ w₂) :
    hbInitW v ex w₁ w₂ := by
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
        have hob21 := hbW_ext_imp_ob hmp hwf h21 hext21
        have hob12 := ob_of_cae v ex ⟨he1, hm1⟩ ⟨he2, hm2⟩ (Or.inr hco) hext
        exact False.elim (Theorems.ob_asymm hc hob12 hob21)
  · exact Or.inl ⟨hinit1, hpe2⟩

/-- Local DRF for `fr`: under `RaceFreeW v ex P`, every `fr r w` between
    `P`-events is ordered by `hbInitW`. -/
theorem local_drf_fr (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : RaceFreeW v ex P)
    {r w : E} (hpr : P r) (hpw : P w) (hfr : ex.fr r w) :
    hbInitW v ex r w := by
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
      have hobWR := hbW_ext_imp_ob hmp hwf hwr hextWR
      have hobRW := ob_of_cae v ex ⟨hrE, hrM⟩ ⟨hwE, hwM⟩ (Or.inl ⟨w', hrf, hco⟩) hext
      exact False.elim (Theorems.ob_asymm hc hobRW hobWR)

/-- **Local DRF**: on any event predicate `P` free of data races, all `rf`, `co`,
    and `fr` edges between `P`-events are contained in `hbInitW v ex`. -/
theorem local_drf (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) {P : E → Prop} (hdrf : RaceFreeW v ex P) :
    (∀ w r, P w → P r → ex.rf w r → hbInitW v ex w r) ∧
    (∀ w₁ w₂, P w₁ → P w₂ → ex.co w₁ w₂ → hbInitW v ex w₁ w₂) ∧
    (∀ r w, P r → P w → ex.fr r w → hbInitW v ex r w) :=
  ⟨fun _ _ hw hr h => local_drf_rf v ex hmp hwf hc hdrf hw hr h,
   fun _ _ h1 h2 h => local_drf_co v ex hmp hwf hc hdrf h1 h2 h,
   fun _ _ hr hw h => local_drf_fr v ex hmp hwf hc hdrf hr hw h⟩

/-! ## Global DRF-SC (`drf_sc`) -/

/-- Under `Global`, every step of `poExpM | rf | co | fr` is in `hbInitW`. -/
theorem scStep_sub_hbInit (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) (hdrf : Global v ex) :
    Included (scStep ex) (hbInitW v ex) := by
  intro a b h
  rcases h with hpo | (hrf | (hco | hfr))
  · have ⟨hpa, hpb⟩ := isPE_of_intRel ex (hmp.po_int a b hpo.2.2.2.2)
    exact Or.inr ⟨hpa, hpb, TransGen.single (Or.inl hpo)⟩
  · exact local_drf_rf v ex hmp hwf hc hdrf trivial trivial hrf
  · exact local_drf_co v ex hmp hwf hc hdrf trivial trivial hco
  · exact local_drf_fr v ex hmp hwf hc hdrf trivial trivial hfr

private theorem rPlus_hbInit_imp_hbInit {x y : E} (h : rPlus (hbInitW v ex) x y) :
    hbInitW v ex x y := by
  induction h with
  | single hxy => exact hxy
  | tail _ hbc ih => exact hbInit_trans v ex _ _ _ ih hbc

/-- **T2 (DRF-SC)**: Every `Cat.Consistent` multi-PE EL0 execution that is
    `Global` is `SequentiallyConsistent` (`Acyclic (poExpM | rf | co | fr)`). -/
theorem drf_sc (hmp : MultiPEExec v ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) (hdrf : Global v ex) :
    SequentiallyConsistent ex := by
  refine ⟨?_, hmp.rf_total⟩
  intro a hcyc
  have hsub := scStep_sub_hbInit v ex hmp hwf hc hdrf
  have htr : rPlus (hbInitW v ex) a a := TransGen.mono hsub hcyc
  have hhb : hbInitW v ex a a := rPlus_hbInit_imp_hbInit v ex htr
  exact hbInit_irrefl v ex hmp hwf hc a hhb

end IsaWitness.Release.WriteBack.Wide
