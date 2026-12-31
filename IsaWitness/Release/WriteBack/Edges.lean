/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Collapse
public import IsaWitness.Release.WriteBack.Runs
public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
set_option autoImplicit false
section
variable {E : Type} {facts : Failures E} {v : Variant} {b : CandidateExec E} {wb : E → Prop}
  {ex : CandidateExec (Ev wb)}

/-! ## Cross-thread edges of the collapsed graph -/

/-- A `co` or `fr` edge of the collapsed graph is one of `ex`. -/
theorem collapse_ca (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) {a c : E}
    (h : (collapse ex).co a c ∨ (collapse ex).fr a c) : ex.ca (.log a) (.log c) := by
  rcases h with h | ⟨w0, hsrc, hco⟩
  · exact .inr h
  · obtain ⟨s, hs, _, hup⟩ := src_co hb hr hc hsrc
    exact .inl ⟨s, hs, hup c hco⟩

/-- An edge of the collapsed graph between two threads: `ob` in `ex`, or it runs through a
write-back `k` that belongs to the thread of one of the two events. -/
theorem collapse_ext (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) {a c : E}
    (h : (collapse ex).rf a c ∨ (collapse ex).co a c ∨ (collapse ex).fr a c)
    (hext : ex.extRel (.log a) (.log c)) :
    Cat.ob v ex (.log a) (.log c) ∨
      (∃ r h, Cat.ob v ex (.log a) (.back r h) ∧ ex.po (.back r h) (.log c) ∧ b.R c) ∨
      (∃ r h, b.W a ∧ ex.po (.log a) (.back r h) ∧ Cat.ob v ex (.back r h) (.log c) ∧ b.R c) := by
  have hmp := multiPE hb hr
  have hwf := hr.wf
  rcases h with hsrc | hca
  · obtain ⟨hWa, hRc, _⟩ := src_type hb hr hsrc
    have hRc' := (R_log hr c).1 hRc
    obtain ⟨s, hs, hor, _⟩ := src_co hb hr hc hsrc
    rcases hor with e | ⟨⟨r, hw, e⟩, hco⟩
    · subst e; exact .inl (ob_rfe hmp (m_of_w hWa) (m_of_r hRc) hs hext)
    · subst e
      obtain ⟨hWs, _, hls⟩ := hwf.rf_type _ _ hs
      have hEs := hmp.all_exp_m _ (m_of_w hWs)
      have hEa := hmp.all_exp_m _ (m_of_w hWa)
      have hEc := hmp.all_exp_m _ (m_of_r hRc)
      by_cases h1 : ex.intRel (.log a) (.back r hw)
      · refine .inr (.inr ⟨r, hw, (W_log hr _).1 hWa, ?_, ?_, hRc'⟩)
        · rcases hmp.po_total_int _ _ h1 hEa (m_of_w hWa) hEs (m_of_w hWs)
            (fun e => by cases e) with h | h
          · exact h
          · exact (Theorems.coherence_ww hc ⟨hEs, hWs⟩ ⟨hEa, hWa⟩ h
              (sameLoc_of hmp (m_of_w hWs) (m_of_w hWa)
                (locRel_symm (hwf.co_loc _ _ hco).2.2)) hco).elim
        · exact ob_rfe hmp (m_of_w hWs) (m_of_r hRc) hs fun h2 => hext (int_trans h1 h2)
      · have hob := ob_cae hmp (m_of_w hWa) (m_of_w hWs) (.inr hco) h1
        by_cases h2 : ex.intRel (.back r hw) (.log c)
        · refine .inr (.inl ⟨r, hw, hob, ?_, hRc'⟩)
          rcases hmp.po_total_int _ _ h2 hEs (m_of_w hWs) hEc (m_of_r hRc)
            (fun e => by cases e) with h | h
          · exact h
          · exact (Theorems.coherence_rw hc ⟨hEc, hRc⟩ ⟨hEs, hWs⟩ h
              (sameLoc_of hmp (m_of_r hRc) (m_of_w hWs) (locRel_symm hls)) hs).elim
        · exact .inl (Theorems.ob_trans hob (ob_rfe hmp (m_of_w hWs) (m_of_r hRc) hs h2))
  · have h := collapse_ca hb hr hc hca
    have hMa : ex.M (.log a) := by
      rcases h with ⟨w, h1, _⟩ | h1
      · exact m_of_r (hwf.rf_type _ _ h1).2.1
      · exact m_of_w (hwf.co_loc _ _ h1).1
    have hMc : ex.M (.log c) := by
      rcases h with ⟨w, _, h1⟩ | h1 <;> exact m_of_w (hwf.co_loc _ _ h1).2.1
    exact .inl (ob_cae hmp hMa hMc h hext)
/-- `collapse_hb` with the wider happens-before. -/
theorem collapse_hbW (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) {Q : E → Prop} (hdrf : RaceFreeW v ex (OnLog Q))
    {a c : E} (hQa : Q a) (hQc : Q c) (hpa : (b.ev a).tid.isSome = true)
    (hpc : (b.ev c).tid.isSome = true)
    (h : (collapse ex).rf a c ∨ (collapse ex).co a c ∨ (collapse ex).fr a c)
    (hext : ex.extRel (.log a) (.log c)) : hbW v ex (.log a) (.log c) := by
  have hmp := multiPE hb hr
  have hwf := hr.wf
  have hPa : OnLog (wb := wb) Q (.log a) := ⟨a, rfl, hQa⟩
  have hPc : OnLog (wb := wb) Q (.log c) := ⟨c, rfl, hQc⟩
  have hIa : DRFSC.isPE ex (.log a) := by
    show (ex.ev (.log a)).tid.isSome = true
    rw [tid_root hr]; exact hpa
  have hIc : DRFSC.isPE ex (.log c) := by
    show (ex.ev (.log c)).tid.isSome = true
    rw [tid_root hr]; exact hpc
  have hconf : DRFSC.Conflicting v ex (.log a) (.log c) := by
    rcases h with hsrc | hca
    · obtain ⟨hW, hR, hl⟩ := src_type hb hr hsrc
      exact ⟨hmp.all_exp_m _ (m_of_w hW), m_of_w hW, hmp.all_exp_m _ (m_of_r hR), m_of_r hR,
        fun e => by rw [e] at hW; exact not_r_and_w hR hW,
        sameLoc_of hmp (m_of_w hW) (m_of_r hR) hl, .inl hW⟩
    · rcases collapse_ca hb hr hc hca with ⟨w, h1, h2⟩ | h2
      · obtain ⟨_, hR, hl1⟩ := hwf.rf_type _ _ h1
        obtain ⟨_, hW, hl2⟩ := hwf.co_loc _ _ h2
        exact ⟨hmp.all_exp_m _ (m_of_r hR), m_of_r hR, hmp.all_exp_m _ (m_of_w hW), m_of_w hW,
          fun e => by rw [e] at hR; exact not_r_and_w hR hW,
          sameLoc_of hmp (m_of_r hR) (m_of_w hW)
            (hmp.locRel_trans _ _ _ (locRel_symm hl1) hl2), .inr hW⟩
      · obtain ⟨hWa, hWc, hl⟩ := hwf.co_loc _ _ h2
        exact ⟨hmp.all_exp_m _ (m_of_w hWa), m_of_w hWa, hmp.all_exp_m _ (m_of_w hWc),
          m_of_w hWc, fun e => by rw [e] at h2; exact hwf.co_irrefl _ h2,
          sameLoc_of hmp (m_of_w hWa) (m_of_w hWc) hl, .inl hWa⟩
  rcases hdrf _ _ hPa hPc hIa hIc hconf hext with hhb | hhb
  · exact hhb
  · exfalso
    have hext' : ex.extRel (.log c) (.log a) := fun hi => hext (int_symm hi)
    have hob : Cat.ob v ex (.log c) (.log a) := hbW_ext_imp_ob hmp hwf hhb hext'
    rcases collapse_ext hb hr hc h hext with h1 | ⟨r, hw, h1, h2, hRc⟩ | ⟨r, hw, _, h1, h2, hRc⟩
    · exact hc.external _ (Theorems.ob_trans hob h1)
    · -- `back r` is in the thread of `c`: `back r` po `c` hb `a`, and `a` ob `back r`
      have hWk : ex.W (.back r hw) := (hwf.rmw_type _ _ (back_rmw hr r hw)).2.1
      have hRc' : ex.R (.log c) := (R_log hr c).2 hRc
      have hpo : DRFSC.poExpM ex (.back r hw) (.log c) :=
        ⟨hmp.all_exp_m _ (m_of_w hWk), m_of_w hWk, hmp.all_exp_m _ (m_of_r hRc'), m_of_r hRc', h2⟩
      have hk : hbW v ex (.back r hw) (.log a) := TransGen.trans (.single (.inl hpo)) hhb
      have hke : ex.extRel (.back r hw) (.log a) := fun hi =>
        hext (int_trans (int_symm hi) (hmp.po_int _ _ h2))
      exact hc.external _ (Theorems.ob_trans h1 (hbW_ext_imp_ob hmp hwf hk hke))
    · -- `back r` is in the thread of `a`: `c` hb `a` po `back r`, and `back r` ob `c`
      have hWk : ex.W (.back r hw) := (hwf.rmw_type _ _ (back_rmw hr r hw)).2.1
      have hpo : DRFSC.poExpM ex (.log a) (.back r hw) :=
        ⟨hconf.1, hconf.2.1, hmp.all_exp_m _ (m_of_w hWk), m_of_w hWk, h1⟩
      have hk : hbW v ex (.log c) (.back r hw) := TransGen.trans hhb (.single (.inl hpo))
      have hke : ex.extRel (.log c) (.back r hw) := fun hi =>
        hext (int_symm (int_trans hi (int_symm (hmp.po_int _ _ h1))))
      exact hc.external _ (Theorems.ob_trans h2 (hbW_ext_imp_ob hmp hwf hk hke))

end
end IsaWitness.Release.WriteBack
