/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Theorems

/-!
# T1: Single-PE Axiomatic Consistency = Sequential Semantics (L1 Theorem)

Proves the full bi-directional equivalence on single-PE EL0 executions:

  `singlePE_consistent_iff_sequential : Cat.Consistent v ex ↔ Sequential v ex`

- Direction 1 (`singlePE_consistent_implies_sequential`):
  Every `Cat.Consistent` single-PE execution satisfies `Sequential` (`co` agrees
  with `po`, every explicit read has an `rf` source, and no future/self/stale
  reads occur).
- Corollary (`reads_latest`):
  Under `SinglePEExec` (`rf_total`, `rf_val`, `po_total_m`) + `WellFormed` +
  `Sequential`, every explicit read `r` reads from a unique write `w` with
  matching value that is either the `po`-latest explicit write before `r` to the
  same location, or `IW` if no explicit write precedes `r`.
- Direction 2 (`singlePE_sequential_implies_consistent`):
  Every sequentially executed single-PE execution satisfies all four `aarch64.cat`
  EL0 axioms (`external`, `coRW`, `coWM`, `atomic`).
- EL0 scope: `no_tag` and `all_exp_m` exclude MTE/Tag and implicit accesses.
-/
namespace IsaWitness.Std.MemModel.SinglePE

set_option autoImplicit false
@[expose] public section

variable {E : Type} (v : Variant) (ex : CandidateExec E)

/-- Non-init events belong to the single PE (`tid.isSome`). -/
def isPE (e : E) : Prop := (ex.ev e).tid.isSome = true

/-- Init events have `tid = none` (`IW`). -/
def isInit (e : E) : Prop := (ex.ev e).tid = none

/-- Structural characterization of a single-PE EL0 execution. -/
structure SinglePEExec where
  one_thread : ∀ a b, isPE ex a → isPE ex b → (ex.ev a).tid = (ex.ev b).tid
  po_pe : ∀ a b, ex.po a b → isPE ex a ∧ isPE ex b
  po_irrefl : Irreflexive ex.po
  po_trans : Transitive ex.po
  po_total_m : ∀ a b, isPE ex a → isPE ex b →
    ex.Exp a → ex.M a → ex.Exp b → ex.M b →
    a ≠ b → ex.po a b ∨ ex.po b a
  rf_total : ∀ r, ex.R r → ∃ w, ex.rf w r
  rf_val : ∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val
  init_co_min : ∀ a b, ex.co a b → isPE ex b
  init_co_lt_pe : ∀ iw w, isInit ex iw → isPE ex w → ex.W iw → ex.W w →
    ex.locRel v iw w → ex.co iw w
  read_pe : ∀ r, ex.R r → isPE ex r
  init_is_w : ∀ a, isInit ex a → ex.W a
  no_tag : ∀ a, ¬ ex.Tag a
  all_exp_m : ∀ a, ex.M a → ex.Exp a
  sm_pe : ∀ a b, ex.sm a b → (isPE ex a ↔ isPE ex b)
  /-- Strict execution order on PE events extending `po`, `iico*`, `rmw`, and `sm`-closed. -/
  ord : Rel E
  ord_irrefl : Irreflexive ord
  ord_trans : Transitive ord
  ord_pe : ∀ a b, ord a b → isPE ex a ∧ isPE ex b
  po_sub_ord : Included ex.po ord
  iicoData_sub_ord : Included ex.iicoData ord
  iicoCtrl_sub_ord : Included ex.iicoCtrl ord
  iicoOrder_sub_ord : Included ex.iicoOrder ord
  rmw_sub_ord : Included ex.rmw ord
  sm_comp_ord : ∀ a b c, ord a b → ex.sm b c → ord a c

/-- Sequential memory semantics for a single-PE execution along `po`. -/
structure Sequential : Prop where
  co_iff_po : ∀ w₁ w₂, isPE ex w₁ → isPE ex w₂ →
    ex.Exp w₁ → ex.W w₁ → ex.Exp w₂ → ex.W w₂ →
    Cat.sameLoc v ex w₁ w₂ → ex.locRel v w₁ w₂ → w₁ ≠ w₂ →
    (ex.co w₁ w₂ ↔ ex.po w₁ w₂)
  no_future_rf : ∀ r w, ex.Exp r → ex.R r → ex.Exp w → ex.W w →
    ex.po r w → Cat.sameLoc v ex r w → ¬ ex.rf w r
  no_rmw_self_rf : ∀ r w, ex.Exp r → ex.R r → ex.Exp w → ex.W w →
    ex.rmw r w → ¬ ex.rf w r
  exists_rf : ∀ r, ex.Exp r → ex.R r → ∃ w, ex.rf w r
  no_stale_rf : ∀ w₁ w₂ r, ex.Exp w₂ → ex.W w₂ → ex.Exp r → ex.R r →
    ex.po w₂ r → Cat.sameLoc v ex w₂ r → ex.rf w₁ r → ¬ ex.co w₁ w₂

/-! ## Symmetry of `locRel` and `sameLoc` -/

private theorem locRel_symm {a b : E} (h : ex.locRel v a b) : ex.locRel v b a := by
  cases hm : v.mixed <;> simp [CandidateExec.locRel, hm] at h ⊢
  · simp [Event.sameExactLoc] at h ⊢
    cases h1 : (ex.ev a).loc <;> cases h2 : (ex.ev b).loc <;> simp_all
  · simp [Event.overlapsLoc] at h ⊢
    cases h1 : (ex.ev a).loc <;> cases h2 : (ex.ev b).loc <;> simp_all

private theorem sameLoc_symm (hsp : SinglePEExec v ex) {a b : E}
    (h : Cat.sameLoc v ex a b) : Cat.sameLoc v ex b a := by
  rcases h with ⟨y, ⟨x, ⟨hx, hxa⟩, hloc⟩, ⟨hy, hyb⟩⟩ | ⟨y, ⟨x, ⟨hx, hxa⟩, _⟩, _⟩
  · subst x; subst y
    exact Or.inl ⟨a, ⟨b, ⟨rfl, hyb⟩, locRel_symm v ex hloc⟩, ⟨rfl, hxa⟩⟩
  · subst x; exact False.elim (hsp.no_tag a hxa.1)

/-! ## Direction 1: `Cat.Consistent → Sequential` -/

theorem singlePE_consistent_implies_sequential
    (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v) (hc : Cat.Consistent v ex) :
    Sequential v ex where
  co_iff_po := by
    intro w₁ w₂ hp₁ hp₂ he₁ hw₁ he₂ hw₂ hloc hlocRel hne
    constructor
    · intro hco
      have hm₁ : ex.M w₁ := by
        simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hw₁
      have hm₂ : ex.M w₂ := by
        simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hw₂
      rcases hsp.po_total_m w₁ w₂ hp₁ hp₂ he₁ hm₁ he₂ hm₂ hne with h12 | h21
      · exact h12
      · have hloc21 := sameLoc_symm v ex hsp hloc
        exact False.elim (Theorems.coherence_ww hc ⟨he₂, hw₂⟩ ⟨he₁, hw₁⟩ h21 hloc21 hco)
    · intro hpo
      exact Theorems.coherence_ww_total hc hwf ⟨he₁, hw₁⟩ ⟨he₂, hw₂⟩ hne hpo hloc hlocRel
  no_future_rf := fun r w hr1 hr2 hw1 hw2 hpo hloc =>
    Theorems.coherence_rw hc ⟨hr1, hr2⟩ ⟨hw1, hw2⟩ hpo hloc
  no_rmw_self_rf := fun r w hr1 hr2 hw1 hw2 hrmw =>
    Theorems.coherence_rmw_no_rf_self hc ⟨hr1, hr2⟩ ⟨hw1, hw2⟩ hrmw
  exists_rf := fun r _ hr2 => hsp.rf_total r hr2
  no_stale_rf := fun w₁ w₂ r hw1 hw2 hr1 hr2 hpo hloc hrf =>
    Theorems.coherence_wr hc ⟨hw1, hw2⟩ ⟨hr1, hr2⟩ hpo hloc hrf

/-! ## Compositional inclusion lemmas into `hsp.ord` -/

private theorem sub_union {r₁ r₂ s : Rel E}
    (h₁ : Included r₁ s) (h₂ : Included r₂ s) : Included (rUnion r₁ r₂) s := by
  intro a b h; cases h with | inl h => exact h₁ _ _ h | inr h => exact h₂ _ _ h

private theorem sub_inter_l {r₁ r₂ s : Rel E} (h : Included r₁ s) :
    Included (rInter r₁ r₂) s := fun a b hab => h a b hab.1

private theorem sub_inter_r {r₁ r₂ s : Rel E} (h : Included r₂ s) :
    Included (rInter r₁ r₂) s := fun a b hab => h a b hab.2

private theorem sub_diff_l {r₁ r₂ s : Rel E} (h : Included r₁ s) :
    Included (rDiff r₁ r₂) s := fun a b hab => h a b hab.1

private theorem sub_idOn_l {S : ESet E} {r s : Rel E} (h : Included r s) :
    Included (rComp (rIdOn S) r) s := by
  intro a b ⟨x, ⟨hax, _⟩, hxb⟩; subst x; exact h a b hxb

private theorem sub_idOn_r {S : ESet E} {r s : Rel E} (h : Included r s) :
    Included (rComp r (rIdOn S)) s := by
  intro a b ⟨x, hax, ⟨hxb, _⟩⟩; subst x; exact h a b hax

private theorem sub_comp {r₁ r₂ s : Rel E} (ht : Transitive s)
    (h₁ : Included r₁ s) (h₂ : Included r₂ s) : Included (rComp r₁ r₂) s := by
  intro a c ⟨b, hab, hbc⟩; exact ht a b c (h₁ a b hab) (h₂ b c hbc)

private theorem sub_transGen {r s : Rel E} (ht : Transitive s)
    (h : Included r s) : Included (TransGen r) s := by
  intro a b hab
  induction hab with
  | single h1 => exact h _ _ h1
  | tail _ h2 ih => exact ht _ _ _ ih (h _ _ h2)

private theorem sub_empty {r s : Rel E} (he : EmptyRel r) : Included r s :=
  fun a b h => False.elim (he a b h)

private theorem empty_comp_l {r₁ r₂ : Rel E} (h : EmptyRel r₁) : EmptyRel (rComp r₁ r₂) :=
  fun _ _ ⟨_, h1, _⟩ => h _ _ h1

private theorem empty_comp_r {r₁ r₂ : Rel E} (h : EmptyRel r₂) : EmptyRel (rComp r₁ r₂) :=
  fun _ _ ⟨_, _, h2⟩ => h _ _ h2

private theorem tcBefore_empty (hsp : SinglePEExec v ex) : EmptyRel (Cat.tcBefore ex) := by
  intro a b h
  rcases h with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, h1⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact hsp.no_tag _ h1

private theorem tcIb_empty (hsp : SinglePEExec v ex) : EmptyRel (Cat.tcIb ex) :=
  empty_comp_l (tcBefore_empty v ex hsp)

/-! ## Inclusion of `localHwReqs` into `hsp.ord` -/

private theorem iicoDataPlus_sub (hsp : SinglePEExec v ex) :
    Included (Cat.iicoDataPlus ex) hsp.ord :=
  sub_transGen hsp.ord_trans hsp.iicoData_sub_ord

private theorem iicoCtrlPlus_sub (hsp : SinglePEExec v ex) :
    Included (Cat.iicoCtrlPlus ex) hsp.ord :=
  sub_transGen hsp.ord_trans hsp.iicoCtrl_sub_ord

private theorem iicoOrderPlus_sub (hsp : SinglePEExec v ex) :
    Included (Cat.iicoOrderPlus ex) hsp.ord :=
  sub_transGen hsp.ord_trans hsp.iicoOrder_sub_ord

private theorem lrrs_sub (hsp : SinglePEExec v ex) : Included (Cat.lrrs ex) hsp.ord :=
  sub_idOn_r (sub_idOn_l (sub_diff_l (sub_inter_l hsp.po_sub_ord)))

private theorem lmws_sub (hsp : SinglePEExec v ex) : Included (Cat.lmws v ex) hsp.ord :=
  sub_idOn_r (sub_idOn_l (sub_inter_l hsp.po_sub_ord))

private theorem lmrs_sub (hsp : SinglePEExec v ex) : Included (Cat.lmrs v ex) hsp.ord :=
  sub_idOn_r (sub_idOn_l (sub_diff_l (sub_inter_l hsp.po_sub_ord)))

private theorem dtrm_sub (hsp : SinglePEExec v ex) : Included (Cat.dtrm v ex) hsp.ord :=
  sub_transGen hsp.ord_trans
    (sub_union (sub_union (sub_idOn_l (lrrs_sub v ex hsp)) (lmrs_sub v ex hsp))
      (iicoDataPlus_sub v ex hsp))

private theorem dataDep_sub (hsp : SinglePEExec v ex) : Included (Cat.dataDep v ex) hsp.ord :=
  sub_idOn_r (sub_comp hsp.ord_trans
    (sub_idOn_r (sub_idOn_l (sub_inter_r hsp.po_sub_ord)))
    (sub_inter_l (iicoDataPlus_sub v ex hsp)))

private theorem addrDep_sub (hsp : SinglePEExec v ex) : Included (Cat.addrDep v ex) hsp.ord :=
  sub_idOn_r (sub_comp hsp.ord_trans
    (sub_idOn_r (sub_idOn_l (sub_inter_r hsp.po_sub_ord)))
    (sub_inter_l (iicoDataPlus_sub v ex hsp)))

private theorem ctrlDep_sub (hsp : SinglePEExec v ex) : Included (Cat.ctrlDep v ex) hsp.ord :=
  sub_comp hsp.ord_trans
    (sub_idOn_r (sub_comp hsp.ord_trans
      (sub_idOn_r (sub_idOn_l (sub_inter_r hsp.po_sub_ord)))
      (iicoDataPlus_sub v ex hsp)))
    hsp.po_sub_ord

private theorem pickDtrm_sub (hsp : SinglePEExec v ex) : Included (Cat.pickDtrm v ex) hsp.ord :=
  sub_transGen hsp.ord_trans (sub_union (dtrm_sub v ex hsp) (iicoCtrlPlus_sub v ex hsp))

private theorem pickAddrDep_sub (hsp : SinglePEExec v ex) :
    Included (Cat.pickAddrDep v ex) hsp.ord :=
  sub_idOn_r (sub_comp hsp.ord_trans
    (sub_idOn_r (sub_idOn_l (sub_inter_r hsp.po_sub_ord)))
    (sub_inter_l (iicoDataPlus_sub v ex hsp)))

private theorem pickDataDep_sub (hsp : SinglePEExec v ex) :
    Included (Cat.pickDataDep v ex) hsp.ord :=
  sub_idOn_r (sub_comp hsp.ord_trans
    (sub_idOn_r (sub_idOn_l (sub_inter_r hsp.po_sub_ord)))
    (sub_inter_l (sub_union (iicoDataPlus_sub v ex hsp)
      (sub_comp hsp.ord_trans (iicoDataPlus_sub v ex hsp) (iicoCtrlPlus_sub v ex hsp)))))

private theorem pickCtrlDep_sub (hsp : SinglePEExec v ex) :
    Included (Cat.pickCtrlDep v ex) hsp.ord :=
  sub_comp hsp.ord_trans
    (sub_idOn_r (sub_comp hsp.ord_trans
      (sub_idOn_r (sub_idOn_l (sub_inter_r hsp.po_sub_ord)))
      (iicoDataPlus_sub v ex hsp)))
    hsp.po_sub_ord

private theorem pickDep_sub (hsp : SinglePEExec v ex) : Included (Cat.pickDep v ex) hsp.ord :=
  sub_diff_l (sub_union
    (sub_union (sub_idOn_l (pickDtrm_sub v ex hsp)) (pickAddrDep_sub v ex hsp))
    (sub_union (pickDataDep_sub v ex hsp) (pickCtrlDep_sub v ex hsp)))

private theorem dsbOb_sub (hsp : SinglePEExec v ex) : Included (Cat.dsbOb ex) hsp.ord :=
  let poPo := fun {S₁ S₂ : ESet E} =>
    sub_comp hsp.ord_trans (sub_idOn_r (S := S₂) (sub_idOn_l (S := S₁) hsp.po_sub_ord))
      hsp.po_sub_ord
  sub_union (sub_union poPo poPo) poPo

private theorem ifbOb_sub (hsp : SinglePEExec v ex) : Included (Cat.ifbOb v ex) hsp.ord := by
  have ifbPo : Included (rComp (rIdOn (Cat.ifbSet v ex)) ex.po) hsp.ord :=
    sub_idOn_l hsp.po_sub_ord
  refine sub_union (sub_union ?_ ?_) (sub_union ?_ ?_)
  · exact sub_union
      (sub_comp hsp.ord_trans (sub_idOn_l (ctrlDep_sub v ex hsp)) ifbPo)
      (sub_comp hsp.ord_trans (sub_idOn_l (pickCtrlDep_sub v ex hsp)) ifbPo)
  · exact sub_union
      (sub_comp hsp.ord_trans
        (sub_comp hsp.ord_trans (sub_idOn_r (sub_idOn_l (addrDep_sub v ex hsp))) hsp.po_sub_ord)
        ifbPo)
      (sub_comp hsp.ord_trans
        (sub_comp hsp.ord_trans
          (sub_idOn_r (sub_idOn_l (pickAddrDep_sub v ex hsp))) hsp.po_sub_ord)
        ifbPo)
  · exact sub_union
      (sub_empty (empty_comp_l (empty_comp_r (tcIb_empty v ex hsp))))
      (sub_comp hsp.ord_trans (dsbOb_sub v ex hsp) ifbPo)
  · exact sub_union
      (sub_empty (empty_comp_l (empty_comp_r (tcIb_empty v ex hsp))))
      (sub_empty (empty_comp_l (empty_comp_l (empty_comp_l
        (empty_comp_r (tcBefore_empty v ex hsp))))))

private theorem dob_sub (hsp : SinglePEExec v ex) : Included (Cat.dob v ex) hsp.ord :=
  sub_union
    (sub_union
      (sub_union (addrDep_sub v ex hsp) (dataDep_sub v ex hsp))
      (sub_union
        (sub_idOn_r (ctrlDep_sub v ex hsp))
        (sub_idOn_r (sub_comp hsp.ord_trans (sub_idOn_r (addrDep_sub v ex hsp)) hsp.po_sub_ord))))
    (sub_union
      (sub_union
        (sub_idOn_r (sub_comp hsp.ord_trans
          (sub_idOn_r (addrDep_sub v ex hsp)) (lmrs_sub v ex hsp)))
        (sub_idOn_r (sub_comp hsp.ord_trans
          (sub_idOn_r (dataDep_sub v ex hsp)) (lmrs_sub v ex hsp))))
      (sub_empty (empty_comp_l (empty_comp_l (empty_comp_l
        (empty_comp_r (tcBefore_empty v ex hsp)))))))

private theorem intrOb_sub (hsp : SinglePEExec v ex) : Included (Cat.intrOb ex) hsp.ord :=
  sub_union (sub_empty (tcIb_empty v ex hsp))
    (sub_idOn_r (sub_idOn_l (iicoOrderPlus_sub v ex hsp)))

private theorem pob_sub (hsp : SinglePEExec v ex) : Included (Cat.pob v ex) hsp.ord :=
  sub_union
    (sub_union (sub_idOn_r (pickAddrDep_sub v ex hsp)) (pickDataDep_sub v ex hsp))
    (sub_union (sub_idOn_r (pickCtrlDep_sub v ex hsp))
      (sub_idOn_r (sub_comp hsp.ord_trans (sub_idOn_r (pickAddrDep_sub v ex hsp)) hsp.po_sub_ord)))

private theorem aob_sub (hsp : SinglePEExec v ex) : Included (Cat.aob v ex) hsp.ord :=
  sub_union
    (sub_idOn_r (sub_idOn_l hsp.rmw_sub_ord))
    (sub_idOn_r (sub_comp hsp.ord_trans (sub_idOn_l hsp.rmw_sub_ord) (lmrs_sub v ex hsp)))

private theorem bob_sub (hsp : SinglePEExec v ex) : Included (Cat.bob ex) hsp.ord :=
  let poPo := fun {S₁ S₂ S₃ : ESet E} =>
    sub_idOn_r (S := S₃) (sub_comp hsp.ord_trans
      (sub_idOn_r (S := S₂) (sub_idOn_l (S := S₁) hsp.po_sub_ord)) hsp.po_sub_ord)
  let po1 := fun {S₁ S₂ : ESet E} => sub_idOn_r (S := S₂) (sub_idOn_l (S := S₁) hsp.po_sub_ord)
  sub_union
    (sub_union (sub_union poPo (sub_union poPo (sub_union poPo poPo))) (sub_union poPo poPo))
    (sub_union (sub_union po1 po1) (sub_union po1 po1))

private theorem poSclOb_sub (hsp : SinglePEExec v ex) : Included (Cat.poSclOb v ex) hsp.ord :=
  let p := fun {S₁ S₂ : ESet E} =>
    sub_idOn_r (S := S₂) (sub_idOn_l (S := S₁) (sub_inter_l hsp.po_sub_ord))
  sub_union (sub_union p p) p

private theorem lob_sub (hsp : SinglePEExec v ex) : Included (Cat.lob v ex) hsp.ord := by
  apply sub_transGen hsp.ord_trans
  refine sub_union
    (sub_union (sub_union (intrOb_sub v ex hsp) (poSclOb_sub v ex hsp))
      (sub_union (dsbOb_sub v ex hsp) (ifbOb_sub v ex hsp)))
    (sub_union (sub_union (sub_union (lmws_sub v ex hsp) ?_)
      (sub_union (dob_sub v ex hsp) (pob_sub v ex hsp)))
      (sub_union (aob_sub v ex hsp) (bob_sub v ex hsp)))
  intro a c ⟨b, hlmws, ⟨x, ⟨y, ⟨hby, _⟩, hsm⟩, ⟨hxc, _⟩⟩⟩
  subst y; subst x
  exact hsp.sm_comp_ord a b c (lmws_sub v ex hsp a b hlmws) hsm

private theorem localHwReqs_sub (hsp : SinglePEExec v ex) :
    Included (Cat.localHwReqs v ex) hsp.ord :=
  sub_transGen hsp.ord_trans
    (sub_union (lob_sub v ex hsp)
      (sub_idOn_r (sub_comp hsp.ord_trans (pickDep_sub v ex hsp) (lob_sub v ex hsp))))

/-! ## Strict single-PE order `spOrder` and `ob ⊆ spOrder` -/

private theorem pe_or_init (a : E) : isPE ex a ∨ isInit ex a := by
  cases h : (ex.ev a).tid with
  | none => exact Or.inr h
  | some _ => exact Or.inl (by simp [isPE, h])

private theorem not_pe_and_init {a : E} (hp : isPE ex a) (hi : isInit ex a) : False := by
  simp only [isPE, isInit] at hp hi
  rw [hi] at hp
  simp at hp

private theorem ext_implies_init (hsp : SinglePEExec v ex) {a b : E}
    (hext : ex.extRel a b) : isInit ex a ∨ isInit ex b := by
  rcases pe_or_init ex a with hpa | hia
  · rcases pe_or_init ex b with hpb | hib
    · exact False.elim (hext ⟨hpa, hsp.one_thread a b hpa hpb⟩)
    · exact Or.inr hib
  · exact Or.inl hia

private def spOrder (hsp : SinglePEExec v ex) (a b : E) : Prop :=
  (isInit ex a ∧ isPE ex b) ∨ hsp.ord a b

private theorem spOrder_irrefl (hsp : SinglePEExec v ex) : Irreflexive (spOrder v ex hsp) := by
  intro a h
  rcases h with ⟨hi, hp⟩ | hord
  · exact not_pe_and_init ex hp hi
  · exact hsp.ord_irrefl a hord

private theorem spOrder_trans (hsp : SinglePEExec v ex) : Transitive (spOrder v ex hsp) := by
  intro a b c hab hbc
  rcases hab with ⟨hia, hpb⟩ | h1
  · rcases hbc with ⟨hib, _⟩ | h2
    · exact False.elim (not_pe_and_init ex hpb hib)
    · exact Or.inl ⟨hia, (hsp.ord_pe b c h2).2⟩
  · rcases hbc with ⟨hib, _⟩ | h2
    · exact False.elim (not_pe_and_init ex (hsp.ord_pe a b h1).2 hib)
    · exact Or.inr (hsp.ord_trans a b c h1 h2)

private theorem ca_target_pe (hsp : SinglePEExec v ex) {a b : E} (hca : ex.ca a b) : isPE ex b := by
  rcases hca with ⟨_, _, hco⟩ | hco
  · exact hsp.init_co_min _ _ hco
  · exact hsp.init_co_min _ _ hco

private theorem rf_ext_init_to_pe (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v)
    {a b : E} (hrf : ex.rf a b) (hext : ex.extRel a b) : isInit ex a ∧ isPE ex b := by
  have hpb := hsp.read_pe b (hwf.rf_type a b hrf).2.1
  rcases ext_implies_init v ex hsp hext with hia | hib
  · exact ⟨hia, hpb⟩
  · exact False.elim (not_pe_and_init ex hpb hib)

private theorem ca_ext_init_to_pe (hsp : SinglePEExec v ex)
    {a b : E} (hca : ex.ca a b) (hext : ex.extRel a b) : isInit ex a ∧ isPE ex b := by
  have hpb := ca_target_pe v ex hsp hca
  rcases ext_implies_init v ex hsp hext with hia | hib
  · exact ⟨hia, hpb⟩
  · exact False.elim (not_pe_and_init ex hpb hib)

private theorem expHazOb_empty (hsp : SinglePEExec v ex) : EmptyRel (Cat.expHazOb v ex) := by
  intro a b h
  rcases h with ⟨_, ⟨_, ⟨_, ⟨r₂, ⟨r₁, _, ⟨hreq, hr₂⟩⟩, ⟨hca, hext⟩⟩, _⟩, _⟩, _⟩
  subst r₁
  exact not_pe_and_init ex (hsp.read_pe r₂ hr₂.2) (ca_ext_init_to_pe v ex hsp hca hext).1

private theorem obs_sub_spOrder (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v) :
    Included (Cat.obs ex) (spOrder v ex hsp) := by
  intro a b h
  rcases h with ⟨m, hexp, hsca⟩ | ⟨_, htag, _⟩
  · have hm : isInit ex a ∧ isPE ex m := by
      rcases hexp with ⟨x, ⟨y, ⟨hay, _⟩, ⟨hrf, hext⟩⟩, ⟨hxm, _⟩⟩ |
                       ⟨x, ⟨y, ⟨hay, _⟩, ⟨hca, hext⟩⟩, ⟨hxm, _⟩⟩
      · subst y; subst x; exact rf_ext_init_to_pe v ex hsp hwf hrf hext
      · subst y; subst x; exact ca_ext_init_to_pe v ex hsp hca hext
    rcases hsca with ⟨x, ⟨y, ⟨hmy, _⟩, hsm⟩, ⟨hxb, _⟩⟩ | hmb
    · subst y; subst x; exact Or.inl ⟨hm.1, (hsp.sm_pe m b hsm).mp hm.2⟩
    · subst m; exact Or.inl hm
  · rcases htag with ⟨_, _, ⟨_, ⟨_, ht⟩, _⟩⟩ | ⟨_, ⟨_, ⟨_, ⟨_, ht⟩, _⟩, _⟩, _⟩
    · exact False.elim (hsp.no_tag _ ht)
    · exact False.elim (hsp.no_tag _ ht)

private theorem ob_sub_spOrder (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v) :
    Included (Cat.ob v ex) (spOrder v ex hsp) :=
  sub_transGen (spOrder_trans v ex hsp)
    (sub_union
      (sub_union
        (fun a b h => Or.inr (localHwReqs_sub v ex hsp a b h))
        (sub_empty (expHazOb_empty v ex hsp)))
      (obs_sub_spOrder v ex hsp hwf))

/-! ## Direction 2: `Sequential → Cat.Consistent` -/

theorem singlePE_sequential_implies_consistent
    (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v) (hseq : Sequential v ex) :
    Cat.Consistent v ex where
  external := fun a h => spOrder_irrefl v ex hsp a (ob_sub_spOrder v ex hsp hwf a a h)
  coRW := by
    intro r ⟨w, hpoRW, hrf⟩
    rcases hpoRW with (⟨y, ⟨x, ⟨hx, hr⟩, ⟨hpo, hloc⟩⟩, ⟨hy, hw⟩⟩ |
                       ⟨y, ⟨x, ⟨hx, hr⟩, hrmw⟩, ⟨hy, hw⟩⟩) |
                       ⟨_, ⟨x, ⟨hx, ⟨⟨_, htag⟩, _⟩⟩, _⟩, _⟩
    · subst x; subst y; exact hseq.no_future_rf r w hr.1 hr.2 hw.1 hw.2 hpo hloc hrf
    · subst x; subst y; exact hseq.no_rmw_self_rf r w hr.1 hr.2 hw.1 hw.2 hrmw hrf
    · subst x; exact hsp.no_tag r htag
  coWM := by
    intro w ⟨y, hpoWM, hca⟩
    rcases hpoWM with (⟨y', ⟨w', ⟨hw', hw⟩, ⟨hpo, hloc⟩⟩, ⟨hy', hr⟩⟩ |
                       ⟨_, ⟨w', ⟨hw', ⟨⟨_, htag⟩, _⟩⟩, _⟩, _⟩) |
                       ⟨y', ⟨w', ⟨hw', hw⟩, ⟨hpo, hloc⟩⟩, ⟨hy', hw2⟩⟩
    · subst w'; subst y'
      rcases hca with ⟨u, hrf, hco⟩ | hco
      · exact hseq.no_stale_rf u w y hw.1 hw.2 hr.1 hr.2 hpo hloc hrf hco
      · have hwy : ex.W y := (hwf.co_loc y w hco).1
        have hry := hr.2
        simp [CandidateExec.R, CandidateExec.W, CandidateExec.setOf,
          Event.isR, Event.isW] at hry hwy
        rw [hry] at hwy; cases hwy
    · subst w'; exact hsp.no_tag w htag
    · subst w'; subst y'
      rcases hca with ⟨u, hrf, _⟩ | hco
      · have hry : ex.R y := (hwf.rf_type u y hrf).2.1
        have hwy := hw2.2
        simp [CandidateExec.R, CandidateExec.W, CandidateExec.setOf,
          Event.isR, Event.isW] at hry hwy
        rw [hry] at hwy; cases hwy
      · have hne : w ≠ y := fun h => hsp.po_irrefl w (h ▸ hpo)
        have hlocRel := locRel_symm v ex (hwf.co_loc y w hco).2.2
        have hpe := hsp.po_pe w y hpo
        have hco12 :=
          (hseq.co_iff_po w y hpe.1 hpe.2 hw.1 hw.2 hw2.1 hw2.2 hloc hlocRel hne).mpr hpo
        exact hwf.co_irrefl w (hwf.co_trans w y w hco12 hco)
  atomic := by
    intro r w ⟨⟨hrmw, ⟨w', hfr, hco⟩⟩, hnot⟩
    apply hnot
    have hrt := hwf.rmw_type r w hrmw
    have hexpR : ex.Exp r := hsp.all_exp_m r (by
      simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; left; exact hrt.1)
    have hexpW : ex.Exp w := hsp.all_exp_m w (by
      simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hrt.2.1)
    have hw' : ex.W w' := (hwf.co_loc w' w hco).1
    have hexpW' : ex.Exp w' := hsp.all_exp_m w' (by
      simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hw')
    have hpr := hsp.read_pe r hrt.1
    have hpw := (hsp.po_pe r w hrt.2.2.1).2
    have hpw' : isPE ex w' := by
      rcases hfr with ⟨_, _, hco'⟩
      exact hsp.init_co_min _ _ hco'
    refine ⟨⟨w, ⟨r, ⟨rfl, hexpR⟩, hrmw⟩, ⟨rfl, hexpW⟩⟩, ?_⟩
    exact ⟨w', ⟨w', ⟨hfr, ⟨hpr, hsp.one_thread r w' hpr hpw'⟩⟩, ⟨rfl, ⟨hexpW', hw'⟩⟩⟩,
      ⟨hco, ⟨hpw', hsp.one_thread w' w hpw' hpw⟩⟩⟩

/-- **T1 (Single-PE Theorem)**: On any well-formed single-PE EL0 execution,
    `Cat.Consistent` is equivalent to `Sequential`. -/
theorem singlePE_consistent_iff_sequential
    (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v) :
    Cat.Consistent v ex ↔ Sequential v ex :=
  ⟨singlePE_consistent_implies_sequential v ex hsp hwf,
   singlePE_sequential_implies_consistent v ex hsp hwf⟩


/-- **Reads-Latest Corollary (T1)**: Under `SinglePEExec` (`rf_total`, `rf_val`,
    `po_total_m`), `WellFormed`, and `Sequential`, every explicit read `r` has a
    unique write source `w` with matching value `(ex.ev w).val = (ex.ev r).val`
    which is either:
    - a `po`-earlier explicit PE write with no intervening explicit write `w'`
      to the same location `po`-between `w` and `r`, or
    - an init write (`isInit ex w`) with no `po`-earlier explicit PE write to
      the same location before `r`. -/
theorem reads_latest (hsp : SinglePEExec v ex) (hwf : ex.WellFormed v)
    (hseq : Sequential v ex) {r : E} (her : ex.Exp r) (hrr : ex.R r) :
    ∃ w, ex.rf w r ∧ (ex.ev w).val = (ex.ev r).val ∧
      (∀ w', ex.rf w' r → w' = w) ∧
      ((isPE ex w ∧ ex.po w r ∧
          ∀ w', isPE ex w' → ex.Exp w' → ex.W w' →
            Cat.sameLoc v ex w' r → ex.locRel v w w' → ex.po w w' → ¬ ex.po w' r) ∨
       (isInit ex w ∧
          ∀ w', isPE ex w' → ex.Exp w' → ex.W w' →
            Cat.sameLoc v ex w' r → ex.locRel v w w' → ¬ ex.po w' r)) := by
  rcases hseq.exists_rf r her hrr with ⟨w, hrf⟩
  have ⟨hwW, _, hlocWR⟩ := hwf.rf_type w r hrf
  have hwM : ex.M w := by
    simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hwW
  have hrM : ex.M r := by
    simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; left; exact hrr
  have hwE : ex.Exp w := hsp.all_exp_m w hwM
  have hrPE : isPE ex r := hsp.read_pe r hrr
  refine ⟨w, hrf, hsp.rf_val w r hrf, fun w' hrf' => hwf.rf_func w' w r hrf' hrf, ?_⟩
  cases ht : (ex.ev w).tid with
  | none =>
    right
    refine ⟨ht, fun w' hpw' hew' hww' hsame' hlocWW' hpow'r => ?_⟩
    have hco : ex.co w w' := hsp.init_co_lt_pe w w' ht hpw' hwW hww' hlocWW'
    exact hseq.no_stale_rf w w' r hew' hww' her hrr hpow'r hsame' hrf hco
  | some _ =>
    left
    have hwPE : isPE ex w := by unfold isPE; rw [ht]; rfl
    have hneWR : w ≠ r := by
      intro h; subst h
      simp [CandidateExec.R, CandidateExec.W, CandidateExec.setOf, Event.isR, Event.isW] at hrr hwW
      cases hk : (ex.ev w).kind <;> simp [hk] at hrr hwW
    have hpoWR : ex.po w r := by
      rcases hsp.po_total_m w r hwPE hrPE hwE hwM her hrM hneWR with h1 | h2
      · exact h1
      · have hsameRW : Cat.sameLoc v ex r w :=
          Or.inl ⟨w, ⟨r, ⟨rfl, ⟨Or.inl (Or.inl hrM), fun h => hsp.no_tag r h.1⟩⟩,
            locRel_symm v ex hlocWR⟩,
            ⟨rfl, ⟨Or.inl (Or.inl hwM), fun h => hsp.no_tag w h.1⟩⟩⟩
        exact False.elim (hseq.no_future_rf r w her hrr hwE hwW h2 hsameRW hrf)
    refine ⟨hwPE, hpoWR, fun w' hpw' hew' hww' hsame' hlocWW' hpoww' hpow'r => ?_⟩
    have hne : w ≠ w' := fun h => hsp.po_irrefl w (h ▸ hpoww')
    have hw'M : ex.M w' := by
      simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hww'
    have hsameWW' : Cat.sameLoc v ex w w' :=
      Or.inl ⟨w', ⟨w, ⟨rfl, ⟨Or.inl (Or.inl hwM), fun h => hsp.no_tag w h.1⟩⟩, hlocWW'⟩,
        ⟨rfl, ⟨Or.inl (Or.inl hw'M), fun h => hsp.no_tag w' h.1⟩⟩⟩
    have hco : ex.co w w' :=
      (hseq.co_iff_po w w' hwPE hpw' hwE hwW hew' hww' hsameWW' hlocWW' hne).mpr hpoww'
    exact hseq.no_stale_rf w w' r hew' hww' her hrr hpow'r hsame' hrf hco

end
end IsaWitness.Std.MemModel.SinglePE
