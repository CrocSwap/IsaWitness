/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Shape
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open IsaWitness.Std.MemModel
open IsaWitness.Release.WriteBack
set_option autoImplicit false

section Any
variable {F : Type} {v : Variant} {x : CandidateExec F}

/-- Writes reached from `w` by steps "another thread's read-modify-write reads it". -/
inductive RelSeq (x : CandidateExec F) (w : F) : F → Prop
  | refl : RelSeq x w w
  | step {s r s' : F} (h : RelSeq x w s) (hrf : x.rf s r) (hext : x.extRel s r)
      (hrmw : x.rmw r s') : RelSeq x w s'

/-- Release write `w`, acquire read `r`: `r` reads the sequence of `w` from another thread, or
follows an own read-modify-write that did. -/
def syncW (v : Variant) (x : CandidateExec F) : Rel F := fun w r =>
  x.W w ∧ x.L w ∧ x.R r ∧ (x.A r ∨ x.Q r) ∧
  ((∃ s, RelSeq x w s ∧ x.rf s r ∧ x.extRel s r) ∨
   (∃ s r1 s', RelSeq x w s ∧ x.rf s r1 ∧ x.extRel s r1 ∧ x.rmw r1 s' ∧ Cat.lmrs v x s' r))

def hbW (v : Variant) (x : CandidateExec F) : Rel F :=
  rPlus (rUnion (DRFSC.poExpM x) (syncW v x))

/-- Every path of the original happens-before is still a path. -/
theorem hb_sub_hbW {a c : F} (h : DRFSC.hb x a c) : hbW v x a c := by
  have one : ∀ {a c : F}, rUnion (DRFSC.poExpM x) (DRFSC.syncEdge x) a c →
      rUnion (DRFSC.poExpM x) (syncW v x) a c := by
    rintro a c (h | ⟨_, h2, h3, _, h5, h6, h7, h8⟩)
    · exact .inl h
    · exact .inr ⟨h2, h3, h5, h6, .inl ⟨a, .refl, h7, h8⟩⟩
  induction h with
  | single h => exact .single (one h)
  | tail _ h ih => exact .tail ih (one h)

theorem ob_step {a c : F} (h : Cat.lobStep v x a c) : Cat.ob v x a c :=
  Theorems.ob_of_hwReqs (.inl (.single (.inl (.single h))))

theorem ob_rmw (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {r w : F}
    (h : x.rmw r w) : Cat.ob v x r w := by
  obtain ⟨hR, hW, _, _⟩ := hwf.rmw_type _ _ h
  exact ob_step (.inr (.inr (.inl (.inl ⟨w, ⟨r, ⟨rfl, hmp.all_exp_m _ (m_of_r hR), m_of_r hR⟩, h⟩,
    ⟨rfl, hmp.all_exp_m _ (m_of_w hW), m_of_w hW⟩⟩))))

theorem ob_rmw_lmrs (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {r w c : F}
    (h : x.rmw r w) (hl : Cat.lmrs v x w c) (hR : x.R c) (hA : x.A c ∨ x.Q c) :
    Cat.ob v x r c := by
  obtain ⟨hRr, _, _, _⟩ := hwf.rmw_type _ _ h
  have hE := hmp.all_exp_m _ (m_of_r hR)
  refine ob_step (.inr (.inr (.inl (.inr ⟨c, ⟨w, ⟨r, ⟨rfl, hmp.all_exp_m _ (m_of_r hRr),
    m_of_r hRr⟩, h⟩, hl⟩, ⟨rfl, ?_⟩⟩))))
  rcases hA with h | h
  · exact .inl ⟨⟨hE, hR⟩, h⟩
  · exact .inr ⟨⟨hE, hR⟩, h⟩

theorem ob_po_rel (hmp : DRFSC.MultiPEExec v x) {a w : F} (h : DRFSC.poExpM x a w)
    (hW : x.W w) (hL : x.L w) : Cat.ob v x a w :=
  ob_step (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨w, ⟨a, ⟨rfl, .inl ⟨h.1, h.2.1⟩⟩, h.2.2.2.2⟩, ⟨rfl, ⟨⟨hmp.all_exp_m _ (m_of_w hW), hW⟩, hL⟩⟩⟩))))))

theorem ob_acq_po (hmp : DRFSC.MultiPEExec v x) {r c : F} (h : DRFSC.poExpM x r c)
    (hR : x.R r) (hA : x.A r ∨ x.Q r) : Cat.ob v x r c := by
  have hE := hmp.all_exp_m _ (m_of_r hR)
  refine ob_step (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨c, ⟨r, ⟨rfl, ?_⟩, h.2.2.2.2⟩, ⟨rfl, .inl ⟨h.2.2.1, h.2.2.2.1⟩⟩⟩))))))
  rcases hA with h | h
  · exact .inl ⟨⟨hE, hR⟩, h⟩
  · exact .inr ⟨⟨hE, hR⟩, h⟩

theorem ob_rf (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {s r : F} (h : x.rf s r)
    (hext : x.extRel s r) : Cat.ob v x s r :=
  ob_rfe hmp (m_of_w (hwf.rf_type _ _ h).1) (m_of_r (hwf.rf_type _ _ h).2.1) h hext

theorem relSeq_ob (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {w s : F}
    (h : RelSeq x w s) : s = w ∨ Cat.ob v x w s := by
  induction h with
  | refl => exact .inl rfl
  | step _ hrf hext hrmw ih =>
    have h1 := Theorems.ob_trans (ob_rf hmp hwf hrf hext) (ob_rmw hmp hwf hrmw)
    rcases ih with e | ih
    · subst e; exact .inr h1
    · exact .inr (Theorems.ob_trans ih h1)

theorem syncW_ob (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {w r : F}
    (h : syncW v x w r) : Cat.ob v x w r := by
  obtain ⟨_, _, hR, hA, h⟩ := h
  have key : ∀ {s : F}, RelSeq x w s → Cat.ob v x s r → Cat.ob v x w r := by
    intro s hs ho
    rcases relSeq_ob hmp hwf hs with e | h
    · subst e; exact ho
    · exact Theorems.ob_trans h ho
  rcases h with ⟨s, hs, hrf, hext⟩ | ⟨s, r1, s', hs, hrf, hext, hrmw, hl⟩
  · exact key hs (ob_rf hmp hwf hrf hext)
  · exact key hs (Theorems.ob_trans (ob_rf hmp hwf hrf hext) (ob_rmw_lmrs hmp hwf hrmw hl hR hA))

theorem poExpM_trans' (hmp : DRFSC.MultiPEExec v x) {a c d : F} (h1 : DRFSC.poExpM x a c)
    (h2 : DRFSC.poExpM x c d) : DRFSC.poExpM x a d :=
  ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2.1, hmp.po_trans _ _ _ h1.2.2.2.2 h2.2.2.2.2⟩

theorem hbW_split (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {a c : F}
    (h : hbW v x a c) : DRFSC.poExpM x a c ∨
      ∃ w r, (a = w ∨ DRFSC.poExpM x a w) ∧ (x.W w ∧ x.L w) ∧ Cat.ob v x w r ∧
        (x.R r ∧ (x.A r ∨ x.Q r)) ∧ (r = c ∨ DRFSC.poExpM x r c) := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨_, _, .inl rfl, ⟨h.1, h.2.1⟩, syncW_ob hmp hwf h, ⟨h.2.2.1, h.2.2.2.1⟩, .inl rfl⟩
  | tail _ h ih =>
    rcases ih with ih | ⟨w, r, h1, h2, h3, h4, h5⟩
    · rcases h with h | h
      · exact .inl (poExpM_trans' hmp ih h)
      · exact .inr ⟨_, _, .inr ih, ⟨h.1, h.2.1⟩, syncW_ob hmp hwf h, ⟨h.2.2.1, h.2.2.2.1⟩, .inl rfl⟩
    · rcases h with h | h
      · refine .inr ⟨w, r, h1, h2, h3, h4, .inr ?_⟩
        rcases h5 with e | h5
        · subst e; exact h
        · exact poExpM_trans' hmp h5 h
      · refine .inr ⟨w, _, h1, h2, ?_, ⟨h.2.2.1, h.2.2.2.1⟩, .inl rfl⟩
        have ho := syncW_ob hmp hwf h
        rcases h5 with e | h5
        · subst e; exact Theorems.ob_trans h3 ho
        · exact Theorems.ob_trans h3 (Theorems.ob_trans (ob_acq_po hmp h5 h4.1 h4.2) ho)

/-- Between two threads the wider happens-before is still `ob`. -/
theorem hbW_ext_imp_ob (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {a c : F}
    (h : hbW v x a c) (hext : x.extRel a c) : Cat.ob v x a c := by
  rcases hbW_split hmp hwf h with h | ⟨w, r, h1, h2, h3, h4, h5⟩
  · exact (hext (hmp.po_int _ _ h.2.2.2.2)).elim
  · have ha : Cat.ob v x a r := by
      rcases h1 with e | h1
      · subst e; exact h3
      · exact Theorems.ob_trans (ob_po_rel hmp h1 h2.1 h2.2) h3
    rcases h5 with e | h5
    · subst e; exact ha
    · exact Theorems.ob_trans ha (ob_acq_po hmp h5 h4.1 h4.2)

/-- Race freedom with the wider happens-before. `DataRaceFreeAt` implies it. -/
def RaceFreeW (v : Variant) (x : CandidateExec F) (P : F → Prop) : Prop :=
  ∀ a c, P a → P c → DRFSC.isPE x a → DRFSC.isPE x c → DRFSC.Conflicting v x a c →
    x.extRel a c → hbW v x a c ∨ hbW v x c a

theorem raceFreeW_of (P : F → Prop) (h : DRFSC.DataRaceFreeAt v x P) : RaceFreeW v x P :=
  fun a c h1 h2 h3 h4 h5 h6 => (h a c h1 h2 h3 h4 h5 h6).imp hb_sub_hbW hb_sub_hbW

end Any

/-- A path is either program order or architecturally ordered. -/
theorem classify {F : Type} {v : Variant} {x : CandidateExec F}
    (hmp : DRFSC.MultiPEExec v x) (hwf : x.WellFormed v) {a c : F}
    (h : hbW v x a c) : DRFSC.poExpM x a c ∨ Cat.ob v x a c := by
  rcases hbW_split hmp hwf h with h | ⟨w, r, h1, h2, h3, h4, h5⟩
  · exact .inl h
  right
  have ha : Cat.ob v x a r := by
    rcases h1 with e | h1
    · subst e; exact h3
    · exact Theorems.ob_trans (ob_po_rel hmp h1 h2.1 h2.2) h3
  rcases h5 with e | h5
  · subst e; exact ha
  · exact Theorems.ob_trans ha (ob_acq_po hmp h5 h4.1 h4.2)

end IsaWitness.Release.WriteBack
