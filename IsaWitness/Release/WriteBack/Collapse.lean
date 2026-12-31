/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Order
public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
set_option autoImplicit false
/-- A transitive, irreflexive relation restricted to the members of a list is well-founded. -/
theorem acc_of_list {α : Type} {r : α → α → Prop} (hir : ∀ a, ¬ r a a)
    (htr : ∀ a b c, r a b → r b c → r a c) (l : List α) :
    ∀ x : α, Acc (fun a b => r a b ∧ a ∈ l) x := by
  induction l with
  | nil => intro x; exact Acc.intro x fun y h => absurd h.2 List.not_mem_nil
  | cons c t ih =>
    have h1 : ∀ y, ¬ r c y → Acc (fun a b => r a b ∧ a ∈ c :: t) y := by
      intro y
      induction ih y with
      | intro y _ IH =>
        intro hy
        refine Acc.intro y fun z hz => ?_
        rcases List.mem_cons.1 hz.2 with h | h
        · exact absurd (by rw [← h]; exact hz.1) hy
        · exact IH z ⟨hz.1, h⟩ fun hcz => hy (htr _ _ _ hcz hz.1)
    have hc := h1 c (hir c)
    intro x
    induction ih x with
    | intro x _ IH =>
      refine Acc.intro x fun z hz => ?_
      rcases List.mem_cons.1 hz.2 with h | h
      · rw [h]; exact hc
      · exact IH z ⟨hz.1, h⟩

section
variable {E : Type} {facts : Failures E} {v : Variant} {b : CandidateExec E} {wb : E → Prop}
  {ex : CandidateExec (Ev wb)}

/-! ## The write a read sees through write-backs -/

/-- `Src ex w r`: following write-backs back to their reads, `r` reads from log write `w`. -/
inductive Src (ex : CandidateExec (Ev wb)) : E → E → Prop
  | direct {w r : E} (h : ex.rf (.log w) (.log r)) : Src ex w r
  | through {w r r1 : E} {h1 : wb r1} (h : ex.rf (.back r1 h1) (.log r)) (hs : Src ex w r1) :
      Src ex w r

/-- The direct source `s` of `r` is `w` itself or a write-back `co`-after `w`, and no log write
lies in `co` after `w` and not after `s`. -/
theorem src_co (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) (hc : Cat.Consistent v ex)
    {w r : E} (h : Src ex w r) :
    ∃ s, ex.rf s (.log r) ∧
      (s = .log w ∨ ((∃ r1 h1, s = .back r1 h1) ∧ ex.co (.log w) s)) ∧
      ∀ w', ex.co (.log w) (.log w') → ex.co s (.log w') := by
  have hmp := multiPE hb hr
  have hwf := hr.wf
  induction h with
  | direct h => exact ⟨_, h, .inl rfl, fun _ h' => h'⟩
  | @through r r1 h1 h _ ih =>
    obtain ⟨s, hs, hor, hup⟩ := ih
    obtain ⟨hco, hnone⟩ := back_co hb hr hc h1 hs
    refine ⟨_, h, .inr ⟨⟨r1, h1, rfl⟩, ?_⟩, fun w' hw' => ?_⟩
    · rcases hor with e | ⟨_, h'⟩
      · subst e; exact hco
      · exact hwf.co_trans _ _ _ h' hco
    · have h2 := hup w' hw'
      have hl1 := (hwf.co_loc _ _ hco).2.2
      have hl2 := (hwf.co_loc _ _ h2).2.2
      have hl : ex.locRel v (.back r1 h1) (.log w') :=
        hmp.locRel_trans _ _ _ (locRel_symm hl1) hl2
      rcases hwf.co_total_same_loc (.back r1 h1) (.log w') (hwf.co_loc _ _ hco).2.1
        (hwf.co_loc _ _ h2).2.1 hl (fun e => by cases e) with h3 | h3
      · exact h3
      · exact absurd h3 (hnone _ h2)

theorem src_type (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) {w r : E}
    (h : Src ex w r) :
    ex.W (.log w) ∧ ex.R (.log r) ∧ ex.locRel v (.log w) (.log r) := by
  have hmp := multiPE hb hr
  induction h with
  | direct h => exact hr.wf.rf_type _ _ h
  | @through r r1 h1 h _ ih =>
    obtain ⟨_, h3, h4⟩ := hr.wf.rf_type _ _ h
    have h5 : ex.locRel v (.log r1) (.log r) :=
      (locRel_root hr (.log r1) (.log r)).2 ((locRel_root hr (.back r1 h1) (.log r)).1 h4)
    exact ⟨ih.1, h3, hmp.locRel_trans _ _ _ ih.2.2 h5⟩

/-- The value is the same all along the chain. -/
theorem src_val (hr : WriteBack.Realizes v b facts wb ex) {w r : E} (h : Src ex w r) :
    (b.ev w).val = (b.ev r).val := by
  induction h with
  | direct h =>
    have h' := hr.rf_val _ _ h
    rw [hr.ev] at h'
    exact h'
  | through h _ ih =>
    have h' := hr.rf_val _ _ h
    rw [hr.ev] at h'
    exact ih.trans h'

theorem src_func (hr : WriteBack.Realizes v b facts wb ex) {w w' r : E} (h : Src ex w r)
    (h' : Src ex w' r) : w = w' := by
  induction h with
  | direct h =>
    cases h' with
    | direct h2 =>
      have e := hr.wf.rf_func _ _ _ h h2
      injection e
    | through h2 _ => exact nomatch hr.wf.rf_func _ _ _ h h2
  | through h _ ih =>
    cases h' with
    | direct h2 => exact nomatch hr.wf.rf_func _ _ _ h h2
    | through h2 hs2 =>
      have e := hr.wf.rf_func _ _ _ h h2
      injection e with e
      subst e
      exact ih hs2

/-- Every read has a source, if only finitely many reads write back. -/
theorem src_total (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) (hfin : ∃ l : List E, ∀ r, wb r → r ∈ l) {r : E}
    (hR : ex.R (.log r)) : ∃ w, Src ex w r := by
  have hwf := hr.wf
  obtain ⟨l, hl⟩ := hfin
  let q : E → E → Prop := fun a c => ∃ (ha : wb a) (hc : wb c), ex.co (.back a ha) (.back c hc)
  have hir : ∀ a, ¬ q a a := fun a ⟨_, _, h⟩ => hwf.co_irrefl _ h
  have htr : ∀ a c d, q a c → q c d → q a d :=
    fun a c d ⟨ha, _, h1⟩ ⟨_, hd, h2⟩ => ⟨ha, hd, hwf.co_trans _ _ _ h1 h2⟩
  have hback : ∀ r1, wb r1 → ∃ w, Src ex w r1 := by
    intro r1
    induction acc_of_list hir htr l r1 with
    | intro r1 _ IH =>
      intro h1
      obtain ⟨s, hs⟩ := hr.rf_total _ ((R_log hr r1).2 (hr.failed r1 h1).1)
      cases s with
      | log w => exact ⟨w, .direct hs⟩
      | back r2 h2 =>
        obtain ⟨w, hw⟩ := IH r2 ⟨⟨h2, h1, (back_co hb hr hc h1 hs).1⟩, hl r2 h2⟩ h2
        exact ⟨w, .through hs hw⟩
  obtain ⟨s, hs⟩ := hr.rf_total _ hR
  cases s with
  | log w => exact ⟨w, .direct hs⟩
  | back r1 h1 =>
    obtain ⟨w, hw⟩ := hback r1 h1
    exact ⟨w, .through hs hw⟩

/-! ## The graph on the log events -/

/-- `ex` without its write-backs: a read that saw a write-back gets the log write behind it. -/
@[expose] def collapse (ex : CandidateExec (Ev wb)) : CandidateExec E :=
  { CatEmbed.pull ex Ev.log with rf := Src ex }

theorem collapse_wellFormed (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) :
    (collapse ex).WellFormed v :=
  have hwf := hr.wf
  { rf_type := fun _ _ h => src_type hb hr h
    rf_func := fun _ _ _ h1 h2 => src_func hr h1 h2
    co_loc := fun _ _ h => hwf.co_loc _ _ h
    co_irrefl := fun _ h => hwf.co_irrefl _ h
    co_trans := fun _ _ _ h1 h2 => hwf.co_trans _ _ _ h1 h2
    co_total_same_loc := fun _ _ ha hc hl hne =>
      hwf.co_total_same_loc _ _ ha hc hl fun h => hne (by injection h)
    rmw_type := fun _ _ h => hwf.rmw_type _ _ h }

/-- What a `poRW` pair of the collapsed graph is in `ex`. -/
theorem poRW_log (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) {a c : E}
    (h : Cat.poRW v (collapse ex) a c) :
    ex.R (.log a) ∧ ex.W (.log c) ∧ ex.po (.log a) (.log c) ∧ ex.locRel v (.log a) (.log c) := by
  have hmp := multiPE hb hr
  have h' : Cat.poRW v (CatEmbed.pull ex (Ev.log : E → Ev wb)) a c := h
  have h2 : Cat.poRW v ex (.log a) (.log c) := CatEmbed.poRW_fwd a c h'
  rcases h2 with (⟨_, ⟨_, ⟨rfl, ha⟩, hp, hl⟩, rfl, hw⟩ | ⟨_, ⟨_, ⟨rfl, _⟩, hrm⟩, rfl, _⟩) |
    ⟨_, ⟨_, ⟨rfl, ha⟩, _⟩, _⟩
  · exact ⟨ha.2, hw.2, hp, locRel_of_sameLoc hmp hl⟩
  · exact hr.wf.rmw_type _ _ hrm
  · exact (hmp.no_tag _ ha.1.2).elim

/-- What a `poWM` pair of the collapsed graph is in `ex`. -/
theorem poWM_log (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) {a c : E}
    (h : Cat.poWM v (collapse ex) a c) :
    ex.W (.log a) ∧ ex.po (.log a) (.log c) ∧ Cat.sameLoc v ex (.log a) (.log c) := by
  have hmp := multiPE hb hr
  have h' : Cat.poWM v (CatEmbed.pull ex (Ev.log : E → Ev wb)) a c := h
  have h2 : Cat.poWM v ex (.log a) (.log c) := CatEmbed.poWM_fwd a c h'
  rcases h2 with (⟨_, ⟨_, ⟨rfl, ha⟩, hp, hl⟩, rfl, _⟩ | ⟨_, ⟨_, ⟨rfl, ha⟩, _⟩, _⟩) |
    ⟨_, ⟨_, ⟨rfl, ha⟩, hp, hl⟩, rfl, _⟩
  · exact ⟨ha.2, hp, hl⟩
  · exact (hmp.no_tag _ ha.1.2).elim
  · exact ⟨ha.2, hp, hl⟩

/-- **The collapsed graph satisfies the internal axioms.** (Not the external one.) -/
theorem collapse_internal (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) : Cat.Internal v (collapse ex) := by
  have hmp := multiPE hb hr
  have hwf := hr.wf
  refine ⟨?_, ?_⟩
  · rintro a ⟨c, hrw, hsrc⟩
    obtain ⟨hRa, hWc, hpo, hl⟩ := poRW_log hb hr hrw
    have hEa : ex.Exp (.log a) := hmp.all_exp_m _ (m_of_r hRa)
    have hEc : ex.Exp (.log c) := hmp.all_exp_m _ (m_of_w hWc)
    obtain ⟨s, hs, hor, _⟩ := src_co hb hr hc hsrc
    rcases hor with e | ⟨_, hco⟩
    · subst e
      exact Theorems.coherence_rw hc ⟨hEa, hRa⟩ ⟨hEc, hWc⟩ hpo
        (sameLoc_of hmp (m_of_r hRa) (m_of_w hWc) hl) hs
    · obtain ⟨hWs, _, hlsa⟩ := hwf.rf_type _ _ hs
      have hEs : ex.Exp s := hmp.all_exp_m _ (m_of_w hWs)
      by_cases hint : ex.intRel s (.log a)
      · have hne : s ≠ .log a := fun e => by subst e; exact not_r_and_w hRa hWs
        rcases hmp.po_total_int s (.log a) hint hEs (m_of_w hWs) hEa (m_of_r hRa) hne with h | h
        · exact Theorems.coherence_ww hc ⟨hEs, hWs⟩ ⟨hEc, hWc⟩ (hmp.po_trans _ _ _ h hpo)
            (sameLoc_of hmp (m_of_w hWs) (m_of_w hWc) (hmp.locRel_trans _ _ _ hlsa hl)) hco
        · exact Theorems.coherence_rw hc ⟨hEa, hRa⟩ ⟨hEs, hWs⟩ h
            (sameLoc_of hmp (m_of_r hRa) (m_of_w hWs) (locRel_symm hlsa)) hs
      · have hext : ex.extRel (.log c) s := fun hi =>
          hint (int_symm (int_trans (hmp.po_int _ _ hpo) hi))
        have h1 : Cat.ob v ex s (.log a) := ob_rfe hmp (m_of_w hWs) (m_of_r hRa) hs hint
        have h2 : Cat.ob v ex (.log a) (.log c) := ob_lmws hmp (m_of_r hRa) hWc hpo hl
        have h3 : Cat.ob v ex (.log c) s := ob_cae hmp (m_of_w hWc) (m_of_w hWs) (.inr hco) hext
        exact hc.external _ (Theorems.ob_trans h1 (Theorems.ob_trans h2 h3))
  · rintro a ⟨c, hwm, hca⟩
    obtain ⟨hWa, hpo, hsl⟩ := poWM_log hb hr hwm
    have hEa : ex.Exp (.log a) := hmp.all_exp_m _ (m_of_w hWa)
    rcases hca with ⟨w0, hsrc, hco⟩ | hco
    · obtain ⟨s, hs, _, hup⟩ := src_co hb hr hc hsrc
      have hRc : ex.R (.log c) := (src_type hb hr hsrc).2.1
      exact Theorems.coherence_wr hc ⟨hEa, hWa⟩ ⟨hmp.all_exp_m _ (m_of_r hRc), hRc⟩ hpo hsl hs
        (hup a hco)
    · have hWc : ex.W (.log c) := (hwf.co_loc _ _ hco).1
      exact Theorems.coherence_ww hc ⟨hEa, hWa⟩ ⟨hmp.all_exp_m _ (m_of_w hWc), hWc⟩ hpo hsl hco


/-- Following a finite chain back to its logged source yields a realisation on the original log. -/
theorem collapse_logged (hb : PEShape v b) (hr : Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) (fin : ∃ l : List E, ∀ r, wb r → r ∈ l) :
    Logged v b (collapse ex) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ _ p => by simp only [collapse,CatEmbed.pull,hr.ev,evW]; exact src_val hr p,
    fun _ p => src_total hb hr hc fin p,fun _ _ p => hr.co_tid _ _ p,collapse_wellFormed hb hr⟩
  all_goals
    simp only [collapse,CatEmbed.pull,hr.ev,hr.po,hr.rmw,hr.amo,hr.lxsx,hr.sm,
      hr.iicoData,hr.iicoCtrl,hr.iicoOrder]
    rfl

end
end IsaWitness.Release.WriteBack
