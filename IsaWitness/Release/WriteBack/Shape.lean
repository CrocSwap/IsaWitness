/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Base
public import IsaWitness.Std.MemModel.Export.InstructionData.CatEmbed
public import IsaWitness.Std.MemModel.Export.InstructionFacts.CatEmbed
public import IsaWitness.Std.MemModel.Export.InstructionData.DRFSC
public import IsaWitness.Release.Export.MemModelAtomic
public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open IsaWitness.Std.MemModel
open IsaWitness.Release.WriteBack
set_option autoImplicit false

/-! ## Helpers for any execution -/

section Any
variable {F : Type} {v : Variant} {x : CandidateExec F}

theorem m_of_r {a : F} (h : x.R a) : x.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inl h

theorem m_of_w {a : F} (h : x.W a) : x.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inr h

theorem not_r_and_w {a : F} (hr : x.R a) (hw : x.W a) : False := by
  simp only [CandidateExec.R, CandidateExec.W, CandidateExec.setOf,
    Event.isR, Event.isW] at hr hw
  cases hk : (x.ev a).kind <;> simp [hk] at hr hw

theorem locRel_symm {a c : F} (h : x.locRel v a c) : x.locRel v c a := by
  cases hm : v.mixed <;> simp [CandidateExec.locRel, hm] at h ⊢
  · simp [Event.sameExactLoc] at h ⊢
    cases h1 : (x.ev a).loc <;> cases h2 : (x.ev c).loc <;> simp_all
  · simp [Event.overlapsLoc] at h ⊢
    cases h1 : (x.ev a).loc <;> cases h2 : (x.ev c).loc <;> simp_all

theorem int_symm {a c : F} (h : x.intRel a c) : x.intRel c a := ⟨h.2 ▸ h.1, h.2.symm⟩

theorem int_trans {a c d : F} (h1 : x.intRel a c) (h2 : x.intRel c d) : x.intRel a d :=
  ⟨h1.1, h1.2.trans h2.2⟩

theorem sameLoc_of (hmp : DRFSC.MultiPEExec v x) {a c : F} (ha : x.M a) (hc : x.M c)
    (hl : x.locRel v a c) : Cat.sameLoc v x a c :=
  Or.inl ⟨c, ⟨a, ⟨rfl, ⟨Or.inl (Or.inl ha), fun h => hmp.no_tag a h.1⟩⟩, hl⟩,
    ⟨rfl, ⟨Or.inl (Or.inl hc), fun h => hmp.no_tag c h.1⟩⟩⟩

theorem ob_rfe (hmp : DRFSC.MultiPEExec v x) {a c : F} (ha : x.M a) (hc : x.M c)
    (h : x.rf a c) (hext : x.extRel a c) : Cat.ob v x a c :=
  Theorems.ob_of_obs (Or.inl ⟨c, Or.inl ⟨c, ⟨a, ⟨rfl, hmp.all_exp_m a ha, ha⟩, ⟨h, hext⟩⟩,
    ⟨rfl, hmp.all_exp_m c hc, hc⟩⟩, Or.inr rfl⟩)

theorem ob_cae (hmp : DRFSC.MultiPEExec v x) {a c : F} (ha : x.M a) (hc : x.M c)
    (h : x.ca a c) (hext : x.extRel a c) : Cat.ob v x a c :=
  Theorems.ob_of_obs (Or.inl ⟨c, Or.inr ⟨c, ⟨a, ⟨rfl, hmp.all_exp_m a ha, ha⟩, ⟨h, hext⟩⟩,
    ⟨rfl, hmp.all_exp_m c hc, hc⟩⟩, Or.inr rfl⟩)

/-- An access is ordered before a later write of the same thread to the same address (`lmws`). -/
theorem ob_lmws (hmp : DRFSC.MultiPEExec v x) {a c : F} (ha : x.M a) (hc : x.W c)
    (hpo : x.po a c) (hl : x.locRel v a c) : Cat.ob v x a c := by
  have h : Cat.lmws v x a c :=
    ⟨c, ⟨a, ⟨rfl, Or.inl ⟨hmp.all_exp_m a ha, ha⟩⟩, ⟨hpo, sameLoc_of hmp ha (m_of_w hc) hl⟩⟩,
      ⟨rfl, hmp.all_exp_m c (m_of_w hc), hc⟩⟩
  exact Theorems.ob_of_hwReqs (Or.inl (TransGen.single (Or.inl (TransGen.single
    (Or.inr (Or.inl (Or.inl (Or.inl h))))))))

theorem locRel_of_sameLoc (hmp : DRFSC.MultiPEExec v x) {a c : F} (h : Cat.sameLoc v x a c) :
    x.locRel v a c := by
  rcases h with ⟨_, ⟨_, ⟨rfl, _⟩, h⟩, rfl, _⟩ | ⟨_, ⟨_, ⟨rfl, ht⟩, _⟩, _⟩
  · exact h
  · exact (hmp.no_tag _ ht.1).elim

end Any

/-! ## Skeletons and `MultiPEExec` -/

/-- The part of `DRFSC.MultiPEExec` that speaks of the skeleton only. -/
structure PEShape {E : Type} (v : Variant) (b : CandidateExec E) : Prop where
  po_int : ∀ a c, b.po a c → b.intRel a c
  po_irrefl : ∀ a, ¬ b.po a a
  po_trans : ∀ a c d, b.po a c → b.po c d → b.po a d
  po_total : ∀ a c, b.intRel a c → b.M a → b.M c → a ≠ c → b.po a c ∨ b.po c a
  read_pe : ∀ r, b.R r → (b.ev r).tid.isSome = true
  all_exp : ∀ a, b.M a → b.Exp a
  no_tag : ∀ a, ¬ b.Tag a
  loc_trans : ∀ a c d, b.locRel v a c → b.locRel v c d → b.locRel v a d

section
variable {E : Type} {facts : Failures E} {v : Variant} {b : CandidateExec E} {wb : E → Prop}
  {ex : CandidateExec (Ev wb)}

theorem tid_root (hr : WriteBack.Realizes v b facts wb ex) (a : Ev wb) :
    (ex.ev a).tid = (b.ev a.root).tid := by
  rw [hr.ev]; cases a <;> rfl

theorem int_root (hr : WriteBack.Realizes v b facts wb ex) (a c : Ev wb) :
    ex.intRel a c ↔ b.intRel a.root c.root := by
  unfold CandidateExec.intRel
  rw [tid_root hr a, tid_root hr c]

theorem locRel_root (hr : WriteBack.Realizes v b facts wb ex) (a c : Ev wb) :
    ex.locRel v a c ↔ b.locRel v a.root c.root := by
  unfold CandidateExec.locRel
  rw [hr.ev]
  cases a <;> cases c <;> exact Iff.rfl

theorem R_log (hr : WriteBack.Realizes v b facts wb ex) (a : E) : ex.R (.log a) ↔ b.R a := by
  show (ex.ev (.log a)).isR = true ↔ (b.ev a).isR = true
  rw [hr.ev]; exact Iff.rfl

theorem W_log (hr : WriteBack.Realizes v b facts wb ex) (a : E) : ex.W (.log a) ↔ b.W a := by
  show (ex.ev (.log a)).isW = true ↔ (b.ev a).isW = true
  rw [hr.ev]; exact Iff.rfl

theorem M_root (hr : WriteBack.Realizes v b facts wb ex) {a : Ev wb} (h : ex.M a) : b.M a.root := by
  have h' : (ex.ev a).isM = true := h
  rw [hr.ev] at h'
  cases a with
  | log a => exact h'
  | back r hw => exact m_of_r (hr.failed r hw).1

theorem po_log (hr : WriteBack.Realizes v b facts wb ex) {a c : E} :
    ex.po (.log a) (.log c) ↔ b.po a c := by rw [hr.po]; exact Iff.rfl
theorem po_log_back (hr : WriteBack.Realizes v b facts wb ex) {a r : E} {h : wb r} :
    ex.po (.log a) (.back r h) ↔
      (a = r ∨ b.po a r ∨ (b.po r a ∧ facts a = facts r)) := by rw [hr.po]; exact Iff.rfl
theorem po_back_log (hr : WriteBack.Realizes v b facts wb ex) {r c : E} {h : wb r} :
    ex.po (.back r h) (.log c) ↔ (b.po r c ∧ facts c ≠ facts r) := by rw [hr.po]; exact Iff.rfl
theorem po_back_back (hr : WriteBack.Realizes v b facts wb ex) {r s : E} {h : wb r} {h' : wb s} :
    ex.po (.back r h) (.back s h') ↔ b.po r s := by rw [hr.po]; exact Iff.rfl

/-- A reversed order of roots is possible only within one selected read block. -/
theorem po_root (hr : Realizes v b facts wb ex) {a c : Ev wb} (h : ex.po a c) :
    a.root = c.root ∨ b.po a.root c.root ∨
      (b.po c.root a.root ∧ facts a.root = facts c.root ∧ wb a.root ∧ wb c.root) := by
  cases a with
  | log a =>
    cases c with
    | log c => exact .inr (.inl ((po_log hr).1 h))
    | back s hs =>
      rcases (po_log_back hr).1 h with e | p | ⟨p,e⟩
      · exact .inl e
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨p,e,((hr.whole s hs).2 a (by rw [e])).1,hs⟩)
  | back r hw =>
    cases c with
    | log c => exact .inr (.inl ((po_back_log hr).1 h).1)
    | back s hs => exact .inr (.inl ((po_back_back hr).1 h))

/-- A logged write cannot be a sibling read in a selected block. -/
theorem write_before_back (hr : Realizes v b facts wb ex) {a r : E} {h : wb r}
    (wa : b.W a) (p : ex.po (.log a) (.back r h)) : b.po a r := by
  rcases (po_log_back hr).1 p with e | q | ⟨_,e⟩
  · subst a; exact (not_r_and_w (hr.failed _ h).1 wa).elim
  · exact q
  · have ha := ((hr.whole r h).2 a (by rw [e])).1
    exact (not_r_and_w (hr.failed _ ha).1 wa).elim

/-- **An execution with write-backs is a multi-PE execution**, so the generic theorems
(`DRFSC.drf_sc`, `DRFSC.local_drf`, `Atomic.rmw_no_intervening`) apply to it. -/
theorem multiPE (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) :
    DRFSC.MultiPEExec v ex where
  po_int := by
    intro a c h
    refine (int_root hr a c).2 ?_
    cases a with
    | log a =>
      cases c with
      | log c => exact hb.po_int _ _ ((po_log hr).1 h)
      | back s hs =>
        rcases (po_log_back hr).1 h with e | h' | ⟨h',_⟩
        · subst e; exact ⟨hb.read_pe _ (hr.failed _ hs).1, rfl⟩
        · exact hb.po_int _ _ h'
        · exact int_symm (hb.po_int _ _ h')
    | back r hw =>
      cases c with
      | log c => exact hb.po_int _ _ ((po_back_log hr).1 h).1
      | back s hs => exact hb.po_int _ _ ((po_back_back hr).1 h)
  po_irrefl := by
    intro a h
    cases a with
    | log a => exact hb.po_irrefl a ((po_log hr).1 h)
    | back r hw => exact hb.po_irrefl r ((po_back_back hr).1 h)
  po_trans := by
    intro a c d h1 h2
    rw [hr.po] at h1 h2 ⊢
    have tr := hb.po_trans
    have irr := hb.po_irrefl
    have pack := hr.packed
    unfold Packed at pack
    have all : ∀ i, wb i → ∀ j, facts j = facts i → wb j :=
      fun i p j e => ((hr.whole i p).2 j (by rw [e])).1
    cases a <;> cases c <;> cases d <;> simp only [poW] at * <;> grind
  po_total_int := by
    intro a c hint _ hMa _ hMc hne
    have hi := (int_root hr a c).1 hint
    have hMa' := M_root hr hMa
    have hMc' := M_root hr hMc
    cases a with
    | log a =>
      cases c with
      | log c =>
        rcases hb.po_total a c hi hMa' hMc' (fun e => hne (congrArg Ev.log e)) with h | h
        · exact .inl ((po_log hr).2 h)
        · exact .inr ((po_log hr).2 h)
      | back s hs =>
        by_cases e : a = s
        · exact .inl ((po_log_back hr).2 (.inl e))
        · rcases hb.po_total a s hi hMa' hMc' e with h | h
          · exact .inl ((po_log_back hr).2 (.inr (.inl h)))
          · by_cases eq : facts a = facts s
            · exact .inl ((po_log_back hr).2 (.inr (.inr ⟨h,eq⟩)))
            · exact .inr ((po_back_log hr).2 ⟨h,eq⟩)
    | back r hw =>
      cases c with
      | log c =>
        by_cases e : c = r
        · exact .inr ((po_log_back hr).2 (.inl e))
        · rcases hb.po_total r c hi hMa' hMc' (fun h => e h.symm) with h | h
          · by_cases eq : facts c = facts r
            · exact .inr ((po_log_back hr).2 (.inr (.inr ⟨h,eq⟩)))
            · exact .inl ((po_back_log hr).2 ⟨h,eq⟩)
          · exact .inr ((po_log_back hr).2 (.inr (.inl h)))
      | back s hs =>
        have e : r ≠ s := fun e => hne (by subst e; rfl)
        rcases hb.po_total r s hi hMa' hMc' e with h | h
        · exact .inl ((po_back_back hr).2 h)
        · exact .inr ((po_back_back hr).2 h)
  init_co_min := hr.co_tid
  read_pe := by
    intro r hR
    show (ex.ev r).tid.isSome = true
    rw [tid_root hr r]
    cases r with
    | log r => exact hb.read_pe r ((R_log hr r).1 hR)
    | back r hw => exact hb.read_pe r (hr.failed r hw).1
  all_exp_m := by
    intro a hM
    have h := hb.all_exp _ (M_root hr hM)
    show (ex.ev a).isExplicit = true
    rw [hr.ev]
    cases a <;> exact h
  no_tag := by
    intro a h
    have h' : (ex.ev a).isTag = true := h
    rw [hr.ev] at h'
    cases a with
    | log a => exact hb.no_tag a h'
    | back r hw => exact hb.no_tag r h'
  locRel_trans := fun a c d h1 h2 =>
    (locRel_root hr a d).2 (hb.loc_trans _ _ _ ((locRel_root hr a c).1 h1)
      ((locRel_root hr c d).1 h2))
  rf_total := hr.rf_total
  rf_val := hr.rf_val

/-! ## The write-back is directly `co`-after the write its read saw -/

theorem back_rmw (hr : WriteBack.Realizes v b facts wb ex) (r : E) (h : wb r) :
    ex.rmw (.log r) (.back r h) := by
  rw [hr.rmw]; exact (rfl : r = r)

theorem none_between (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex) (r : E) (h : wb r) :
    Conformance.NoPoInterveningWrite v ex (.log r) (.back r h) := by
  intro c h1 h2 wc loc
  cases c with
  | log c =>
    have p := write_before_back hr ((W_log hr c).1 wc) h2
    exact hb.po_irrefl _ (hb.po_trans _ _ _ ((po_log hr).1 h1) p)
  | back s hs =>
    have p := (po_back_back hr).1 h2
    rcases (po_log_back hr).1 h1 with e | q | ⟨_,eq⟩
    · subst s; exact hb.po_irrefl _ p
    · exact hb.po_irrefl _ (hb.po_trans _ _ _ q p)
    · exact (hr.packed s hs r p eq).1 (locRel_symm ((locRel_root hr _ _).1 loc))

/-- The write-back of `r` is the immediate `co`-successor of the write `r` read from. -/
theorem back_co (hb : PEShape v b) (hr : WriteBack.Realizes v b facts wb ex)
    (hc : Cat.Consistent v ex) {r : E} (h : wb r) {s : Ev wb} (hrf : ex.rf s (.log r)) :
    ex.co s (.back r h) ∧ ∀ w', ex.co s w' → ¬ ex.co w' (.back r h) :=
  Atomic.rmw_reads_co_pred (multiPE hb hr) hr.wf hc (back_rmw hr r h) (none_between hb hr r h) hrf
end
end IsaWitness.Release.WriteBack
