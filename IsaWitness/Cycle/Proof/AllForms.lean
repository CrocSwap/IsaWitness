/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Base.Interface.Enum

/-!
# Form-pattern disjointness over `Cycle.allForms` (D739 stream C, lane-c)

Port of v10 `Cycle.AllForms[.Defs]` and the form-list lemmas of v10 `Cycle.Proof.S7Complete`:
`formsDisjoint` and its soundness, every form is listed, and FSQRT (the one excluded form) is
pattern-disjoint from every other form.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace IsaWitness.Cycle.Proof.AllForms
open IsaWitness.Std IsaWitness.Std.Cycle

-- Enumeration helpers (`Form.ofNat`, `Form.ofNat_ctorIdx`) come with the derived instance.

@[expose] public section

/-- Conservatively decides whether two forms are provably disjoint on all 32-bit words. -/
def formsDisjoint (f1 f2 : Form) : Bool :=
  let shared := f1.mask &&& f2.mask
  if (shared &&& f1.value) != (shared &&& f2.value) then
    true
  else
    let mc := f1.mask ||| f2.mask
    let vc := f1.value ||| f2.value
    (f1.reserved ++ f2.reserved).any (fun c => (c.1 &&& mc == c.1) && (vc &&& c.1 == c.2))

/-- The one excluded form. -/
def fsqrtForm : Form := .«fsqrt_float_aarch64_instrs_float_arithmetic_unary»

/-- Recognizer for `fsqrtForm`. -/
def isFsqrt : Form → Bool
  | .«fsqrt_float_aarch64_instrs_float_arithmetic_unary» => true
  | _ => false

end

public section

theorem formsDisjoint_sound {f1 f2 : Form} (hd : formsDisjoint f1 f2 = true) (w : BitVec 32) :
    ¬ (matchesForm f1 w = true ∧ matchesForm f2 w = true) := by
  rintro ⟨h1, h2⟩
  simp only [matchesForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at h1 h2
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
      cases hc1 : c.1[i] <;> cases hf1 : f1.mask[i] <;> cases hf2 : f2.mask[i] <;>
        cases hw : w[i] <;> simp_all
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact hr1 c hc1 hwc
    · exact hr2 c hc2 hwc

theorem eq_fsqrt_of_isFsqrt {f : Form} (h : isFsqrt f = true) : f = fsqrtForm := by
  cases f <;> first | rfl | cases h

/-- Every form is listed in `allForms`. -/
theorem allForms_mem (f : Form) : f ∈ allForms := by
  have hlt : f.ctorIdx < 786 := by cases f <;> decide
  have hmap : allForms.map Form.ctorIdx = List.range 786 := by decide +kernel
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx := hmap ▸ List.mem_range.2 hlt
  obtain ⟨g, hg, he⟩ := List.mem_map.1 h
  rw [← Form.ofNat_ctorIdx g, he, Form.ofNat_ctorIdx] at hg
  exact hg

/-- FSQRT is pattern-disjoint from every other inventory form. -/
theorem fsqrt_disjoint_all :
    allForms.all (fun g => isFsqrt g || formsDisjoint fsqrtForm g) = true := by
  decide +kernel

end

end IsaWitness.Cycle.Proof.AllForms
