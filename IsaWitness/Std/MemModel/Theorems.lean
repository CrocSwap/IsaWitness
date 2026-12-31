/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.RelLemmas
public import IsaWitness.Std.MemModel.Cat.AArch64

/-!
# L1 Axiomatic Memory Model Meta-Theorems (SC-per-location & Single-PE Coherence)

Proves foundational architectural properties directly from `Cat.Consistent`
(no Mathlib, zero `sorry`, standard axioms only):

1. **Coherence WW (`coherence_ww`)**: For explicit writes `w₁, w₂` to the same
   location with `po w₁ w₂`, `¬ co w₂ w₁`; under `WellFormed`, `co w₁ w₂`.
2. **Coherence WR (`coherence_wr`)**: An explicit read `r` `po`-after an
   explicit write `w` to the same location cannot read from a write `w'`
   coherence-before `w` (`¬ co w' w`).
3. **Coherence RW (`coherence_rw`)**: An explicit read `r` cannot read from a
   `po`-later explicit write `w` to the same location (`¬ rf w r`).
4. **Coherence Intervening Write (`coherence_no_stale_read`)**: Under
   `Cat.Consistent` and `WellFormed`, if explicit writes `w₁, w₂` and explicit
   read `r` access the same location with `po w₁ w₂` and `po w₂ r`, then `r`
   cannot read from `w₁` (`¬ rf w₁ r`).
5. **Coherence RMW (`coherence_rmw_no_rf_self`)**: An explicit read `r` in an
   `rmw` pair `(r, w)` cannot read from its own write `w` (`¬ rf w r`).
6. **External Acyclicity Monotonicity**: `ob` is irreflexive, transitive, and
   contains both `hwReqs` and `obs`.
-/
namespace IsaWitness.Std.MemModel.Theorems

set_option autoImplicit false
@[expose] public section

variable {E : Type} {v : Variant} {ex : CandidateExec E}

/-! ## Helper lemmas for `ob` and `poWM`/`poRW` -/

theorem ob_trans {a b c : E} (h₁ : Cat.ob v ex a b) (h₂ : Cat.ob v ex b c) :
    Cat.ob v ex a c :=
  TransGen.trans h₁ h₂

theorem ob_of_hwReqs {a b : E} (h : Cat.hwReqs v ex a b) : Cat.ob v ex a b :=
  TransGen.single (Or.inl h)

theorem ob_of_obs {a b : E} (h : Cat.obs ex a b) : Cat.ob v ex a b :=
  TransGen.single (Or.inr h)

theorem ob_asymm (hc : Cat.Consistent v ex) {a b : E}
    (h₁ : Cat.ob v ex a b) (h₂ : Cat.ob v ex b a) : False :=
  hc.external a (ob_trans h₁ h₂)

/-! ## SC-per-location (Coherence) theorems -/

/-- Coherence WW: `po`-ordered explicit writes to the same location cannot be
    inverted in `co`. -/
theorem coherence_ww (hc : Cat.Consistent v ex) {w₁ w₂ : E}
    (hw₁ : ex.Exp w₁ ∧ ex.W w₁) (hw₂ : ex.Exp w₂ ∧ ex.W w₂)
    (hpo : ex.po w₁ w₂) (hloc : Cat.sameLoc v ex w₁ w₂) :
    ¬ ex.co w₂ w₁ := by
  intro hco
  apply hc.coWM w₁
  refine ⟨w₂, ?_, Or.inr hco⟩
  exact Or.inr ⟨w₂, ⟨w₁, ⟨rfl, hw₁⟩, ⟨hpo, hloc⟩⟩, ⟨rfl, hw₂⟩⟩

/-- Coherence WW (total): under `WellFormed`, `po`-ordered distinct explicit
    writes to the same location are ordered in `co`. -/
theorem coherence_ww_total (hc : Cat.Consistent v ex) (hwf : ex.WellFormed v)
    {w₁ w₂ : E} (hw₁ : ex.Exp w₁ ∧ ex.W w₁) (hw₂ : ex.Exp w₂ ∧ ex.W w₂)
    (hne : w₁ ≠ w₂) (hpo : ex.po w₁ w₂) (hloc : Cat.sameLoc v ex w₁ w₂)
    (hlocRel : ex.locRel v w₁ w₂) :
    ex.co w₁ w₂ := by
  have htot := hwf.co_total_same_loc w₁ w₂ hw₁.2 hw₂.2 hlocRel hne
  rcases htot with h12 | h21
  · exact h12
  · exact False.elim (coherence_ww hc hw₁ hw₂ hpo hloc h21)

/-- Coherence WR: an explicit read `r` `po`-after an explicit write `w` to the
    same location cannot read from a write `w'` coherence-before `w`. -/
theorem coherence_wr (hc : Cat.Consistent v ex) {w w' r : E}
    (hw : ex.Exp w ∧ ex.W w) (hr : ex.Exp r ∧ ex.R r)
    (hpo : ex.po w r) (hloc : Cat.sameLoc v ex w r)
    (hrf : ex.rf w' r) :
    ¬ ex.co w' w := by
  intro hco
  apply hc.coWM w
  refine ⟨r, ?_, Or.inl ⟨w', hrf, hco⟩⟩
  exact Or.inl (Or.inl ⟨r, ⟨w, ⟨rfl, hw⟩, ⟨hpo, hloc⟩⟩, ⟨rfl, hr⟩⟩)

/-- Coherence RW: an explicit read `r` cannot read from a `po`-later explicit
    write `w` to the same location. -/
theorem coherence_rw (hc : Cat.Consistent v ex) {r w : E}
    (hr : ex.Exp r ∧ ex.R r) (hw : ex.Exp w ∧ ex.W w)
    (hpo : ex.po r w) (hloc : Cat.sameLoc v ex r w) :
    ¬ ex.rf w r := by
  intro hrf
  apply hc.coRW r
  refine ⟨w, ?_, hrf⟩
  exact Or.inl (Or.inl ⟨w, ⟨r, ⟨rfl, hr⟩, ⟨hpo, hloc⟩⟩, ⟨rfl, hw⟩⟩)

/-- Coherence RMW: an explicit read `r` in an `rmw` pair `(r, w)` cannot read
    from its own write `w`. -/
theorem coherence_rmw_no_rf_self (hc : Cat.Consistent v ex) {r w : E}
    (hr : ex.Exp r ∧ ex.R r) (hw : ex.Exp w ∧ ex.W w)
    (hrmw : ex.rmw r w) :
    ¬ ex.rf w r := by
  intro hrf
  apply hc.coRW r
  refine ⟨w, ?_, hrf⟩
  exact Or.inl (Or.inr ⟨w, ⟨r, ⟨rfl, hr⟩, hrmw⟩, ⟨rfl, hw⟩⟩)

/-- Single-PE / Same-Thread Stale-Read Exclusion: if explicit writes `w₁, w₂`
    and explicit read `r` access the same location with `po w₁ w₂` and `po w₂ r`
    (with `w₁ ≠ w₂`), then `r` cannot read from the overwritten write `w₁`. -/
theorem coherence_no_stale_read (hc : Cat.Consistent v ex) (hwf : ex.WellFormed v)
    {w₁ w₂ r : E}
    (hw₁ : ex.Exp w₁ ∧ ex.W w₁) (hw₂ : ex.Exp w₂ ∧ ex.W w₂) (hr : ex.Exp r ∧ ex.R r)
    (hne : w₁ ≠ w₂)
    (hpo12 : ex.po w₁ w₂) (hloc12 : Cat.sameLoc v ex w₁ w₂) (hlocRel12 : ex.locRel v w₁ w₂)
    (hpo2r : ex.po w₂ r) (hloc2r : Cat.sameLoc v ex w₂ r) :
    ¬ ex.rf w₁ r := by
  intro hrf
  have hco12 : ex.co w₁ w₂ := coherence_ww_total hc hwf hw₁ hw₂ hne hpo12 hloc12 hlocRel12
  exact coherence_wr hc hw₂ hr hpo2r hloc2r hrf hco12

/-- Coherence RR (external hazard): if unmarked explicit reads `r₁, r₂` to the same
    location satisfy `po r₁ r₂`, `rf w₁ r₁` (with `w₁` explicit
    and not from an SVE or SME store), `rf w₂ r₂`,
    and `co w₂ w₁` is external to `r₂` (`ext r₂ w₁`, `ext w₁ r₁`), then `ob`
    has a cycle — contradicting `Cat.Consistent`. -/
theorem coherence_rr_ext (hc : Cat.Consistent v ex) {r₁ r₂ w₁ w₂ : E}
    (hr₁ : ex.Exp r₁ ∧ ex.R r₁) (hr₂ : ex.Exp r₂ ∧ ex.R r₂)
    (hplain : ¬ ex.setOf Event.dropsReadHazard r₁ ∧ ¬ ex.setOf Event.dropsReadHazard r₂)
    (hw₁ : ex.Exp w₁ ∧ ex.W w₁) (hwplain : ¬ ex.setOf Event.dropsWriteHazard w₁)
    (hpo : ex.po r₁ r₂) (hloc : Cat.sameLoc v ex r₁ r₂)
    (hrf₁ : ex.rf w₁ r₁) (hext₁ : ex.extRel w₁ r₁)
    (hrf₂ : ex.rf w₂ r₂) (hco : ex.co w₂ w₁) (hext₂ : ex.extRel r₂ w₁) :
    False := by
  have hfr : ex.fr r₂ w₁ := ⟨w₂, hrf₂, hco⟩
  have hhaz : Cat.expHazOb v ex r₁ w₁ := by
    exact ⟨w₁,
      ⟨w₁,
        ⟨w₁,
          ⟨r₂,
            ⟨r₂,
              ⟨r₂,
                ⟨r₂,
                  ⟨r₁, ⟨rfl, hr₁, hplain.1⟩, ⟨hpo, hloc⟩⟩,
                  ⟨rfl, hr₂, hplain.2⟩⟩,
                Or.inr rfl⟩,
              ⟨rfl, hr₂⟩⟩,
            ⟨Or.inl hfr, hext₂⟩⟩,
          ⟨rfl, hw₁⟩⟩,
        Or.inr rfl⟩,
      ⟨rfl, hw₁, hwplain⟩⟩
  have hobs : Cat.obs ex w₁ r₁ := by
    have hm₁ : ex.Exp w₁ ∧ ex.M w₁ :=
      ⟨hw₁.1, by simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; right; exact hw₁.2⟩
    have hm₂ : ex.Exp r₁ ∧ ex.M r₁ :=
      ⟨hr₁.1, by simp [CandidateExec.M, CandidateExec.setOf, Event.isM]; left; exact hr₁.2⟩
    exact Or.inl ⟨r₁, Or.inl ⟨r₁, ⟨w₁, ⟨rfl, hm₁⟩, ⟨hrf₁, hext₁⟩⟩, ⟨rfl, hm₂⟩⟩, Or.inr rfl⟩
  exact ob_asymm hc (ob_of_hwReqs (Or.inr hhaz)) (ob_of_obs hobs)

end
end IsaWitness.Std.MemModel.Theorems
