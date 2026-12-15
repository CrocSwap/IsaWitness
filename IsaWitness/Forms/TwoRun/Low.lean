/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.TwoRun
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg

/-!
# `Forms.TwoRun.Low`: register updates under labels (D1634)

How a framed register update moves low equivalence from one label to the next. A location
outside the update's footprint keeps its agreement (`low_setRegs`, the taint rule: the footprint
may receive secret data and leaves the public set, `Lab.drop`). A footprint location stays public
when the update's values agree (`low_setRegs_pub`, from the program's `Prog.Reads` fact when its
reads are public).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

theorem agree_one {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {l : Loc} (hl : l ∈ ls) :
    Agree [l] r r' := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact h m hl

theorem mem_drop {L : Lab} {ws : List Loc} {l : Loc} (h : l ∈ (L.drop ws).pub) :
    l ∈ L.pub ∧ ∀ w ∈ ws, w.overlaps l = false := by
  simp only [Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    at h
  exact h

theorem drop_sub {L : Lab} {ws fp : List Loc} (hfp : ∀ w ∈ fp, w ∈ ws) :
    ∀ l ∈ (L.drop ws).pub, l ∈ L.pub ∧ ∀ w ∈ fp, w.overlaps l = false :=
  fun _ h => ⟨(mem_drop h).1, fun w hw => (mem_drop h).2 w (hfp w hw)⟩

theorem drop_self {L : Lab} {ws fp : List Loc} (hfp : ∀ w ∈ fp, w ∈ ws) :
    ∀ l ∈ (L.drop ws).pub, l ∈ (L.drop ws).pub ∧ ∀ w ∈ fp, w.overlaps l = false :=
  fun _ h => ⟨h, (drop_sub hfp _ h).2⟩

variable [A : Facts]

theorem agree_frames_pair {fp : Footprint} {g g' : Regs → Regs} (fr : fp.Frames g)
    (fr' : fp.Frames g') {l : Loc} (hl : ∀ w ∈ fp, w.overlaps l = false) {r r' : Regs}
    (h : Agree [l] r r') : Agree [l] (g r) (g' r') :=
  A.agree_trans (A.agree_symm (A.agree_of_frames fr hl r))
    (A.agree_trans h (A.agree_of_frames fr' hl r'))

/-- The taint rule: the footprint may receive secret data; the next label keeps only locations
outside it. -/
theorem low_setRegs {L M : Lab} {g g' : State → Regs → Regs} {fp : Footprint}
    (fr : ∀ s, fp.Frames (g s)) (fr' : ∀ s, fp.Frames (g' s))
    (hpub : ∀ l ∈ M.pub, l ∈ L.pub ∧ ∀ w ∈ fp, w.overlaps l = false)
    (hmem : ∀ pa, M.pubMem pa → L.pubMem pa)
    (hinv : ∀ s : State, L.inv s.regs → M.inv (g s s.regs))
    (hinv' : ∀ s : State, L.inv s.regs → M.inv (g' s s.regs)) :
    ∀ s s', Low L s s' →
      Low M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs } := by
  intro s s' h
  refine ⟨?_, h.choice, h.occ, fun pa hp => h.mem pa (hmem pa hp), hinv s h.inv, hinv' s' h.inv'⟩
  intro l hl
  obtain ⟨hlL, hno⟩ := hpub l hl
  exact agree_frames_pair (fr s) (fr' s') hno (agree_one h.regs hlL) l
    (List.mem_singleton_self l)

/-- A public update: its values agree, so the footprint may stay public. -/
theorem low_setRegs_pub {L M : Lab} {g g' : State → Regs → Regs} {fp : Footprint}
    (fr : ∀ s, fp.Frames (g s)) (fr' : ∀ s, fp.Frames (g' s))
    (hw : ∀ s s', Low L s s' → Agree fp (g s s.regs) (g' s' s'.regs))
    (hpub : ∀ l ∈ M.pub, l ∈ fp ∨ (l ∈ L.pub ∧ ∀ w ∈ fp, w.overlaps l = false))
    (hmem : ∀ pa, M.pubMem pa → L.pubMem pa)
    (hinv : ∀ s : State, L.inv s.regs → M.inv (g s s.regs))
    (hinv' : ∀ s : State, L.inv s.regs → M.inv (g' s s.regs)) :
    ∀ s s', Low L s s' →
      Low M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs } := by
  intro s s' h
  refine ⟨?_, h.choice, h.occ, fun pa hp => h.mem pa (hmem pa hp), hinv s h.inv, hinv' s' h.inv'⟩
  intro l hl
  rcases hpub l hl with hf | ⟨hlL, hno⟩
  · exact hw s s' h l hf
  · exact agree_frames_pair (fr s) (fr' s') hno (agree_one h.regs hlL) l
      (List.mem_singleton_self l)

end IsaWitness.Forms.TwoRun
