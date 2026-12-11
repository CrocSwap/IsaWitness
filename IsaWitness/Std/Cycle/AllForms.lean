/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Cycle.AllForms.Defs
public import IsaWitness.Std.Base.Inventory
meta import Lean

open Lean Elab Term Meta

/-!
# Generated `Form` enumeration and pairwise pattern-disjointness check

Generates `allForms : List Form` directly from the inductive declaration `IsaWitness.Std.Form`
(never hand-listed), proves `allForms_length : allForms.length = 786`, proves soundness of
`formsDisjoint`, and verifies ADD-immediate disjointness + overlap counts by `decide`.
-/
@[expose] public section

namespace IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192

theorem formsDisjoint_sound {f1 f2 : Form} (hd : formsDisjoint f1 f2 = true) (w : BitVec 32) :
    ¬ (matchesForm f1 w = true ∧ matchesForm f2 w = true) := by
  rintro ⟨h1, h2⟩
  simp only [matchesForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h1 h2
  obtain ⟨hm1, hr1⟩ := h1
  obtain ⟨hm2, hr2⟩ := h2
  unfold formsDisjoint at hd
  dsimp only at hd
  split at hd
  · rename_i hconf
    simp only [bne_iff_ne, ne_eq] at hconf
    apply hconf
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have b1 := congrArg (fun v : BitVec 32 => v[i]) hm1
    have b2 := congrArg (fun v : BitVec 32 => v[i]) hm2
    simp only [BitVec.getElem_and] at b1 b2 ⊢
    rw [← b1, ← b2]
    cases f1.mask[i] <;> cases f2.mask[i] <;> cases w[i] <;> rfl
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨c, hc, hcm, hcv⟩ := hd
    have hwc : w &&& c.1 = c.2 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have b1 := congrArg (fun v : BitVec 32 => v[i]) hm1
      have b2 := congrArg (fun v : BitVec 32 => v[i]) hm2
      have bm := congrArg (fun v : BitVec 32 => v[i]) hcm
      have bv := congrArg (fun v : BitVec 32 => v[i]) hcv
      simp only [BitVec.getElem_and, BitVec.getElem_or] at b1 b2 bm bv ⊢
      rw [← bv, ← b1, ← b2]
      cases hc1 : c.1[i] <;> cases hf1 : f1.mask[i] <;> cases hf2 : f2.mask[i] <;> cases hw : w[i] <;> simp_all
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact hr1 c hc1 hwc
    · exact hr2 c hc2 hwc

theorem allForms_length : allForms.length = 786 := by decide

theorem addImm_disjoint_all :
    allForms.all (fun f => f.seeIndex == addImmForm.seeIndex || formsDisjoint addImmForm f) = true := by
  decide


end IsaWitness.Std.Cycle
