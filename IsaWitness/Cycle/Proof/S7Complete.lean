/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Cycle.Proof.AllForms

/-!
# S7b: classification is complete (signed amendment B'; port of v10 `S7Complete`, D739 C)

Every encoding of a witnessed inventory form classifies, provided the inventory holds a witness for
every form outside `excludedForms` and the encoding avoids the form's reserved cubes. The v10
satisfiability witness over the generated table is dropped: sat goes through RefConfig.R1 (D739).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
open IsaWitness.Std IsaWitness.Cycle.Proof.AllForms
namespace IsaWitness.Std.Cycle.Proof

theorem matchesForm_iff (f : Form) (w : BitVec 32) :
    matchesForm f w = true ↔
      (w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) := by
  simp only [matchesForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq]

public section

/-- **S7b (`classify_complete`, signed amendment B').** Every encoding of a witnessed inventory
form that avoids the form's reserved cubes classifies, under an inventory that witnesses every form
outside `Std.Cycle.excludedForms`. -/
theorem s7_classify_complete (inv : InventoryWitnesses)
    (f : Form) (W : FormWitness f) (hinv : inv f = some W) (x : W.spec.Fields)
    (htot : ∀ g, g ∉ Std.Cycle.excludedForms → (inv g).isSome)
    (hres : ∀ c ∈ f.reserved, W.spec.encode x &&& c.1 ≠ c.2) :
    ∃ d : DecodedForm inv, classify inv (W.spec.encode x) = some d := by
  have hmf : matchesForm f (W.spec.encode x) = true :=
    (matchesForm_iff f _).2 ⟨W.spec.encode_mask x, hres⟩
  have hfind : classifyForm (W.spec.encode x) =
      allForms.find? (fun g => matchesForm g (W.spec.encode x)) := rfl
  cases hF : allForms.find? (fun g => matchesForm g (W.spec.encode x)) with
  | none =>
    have := List.find?_eq_none.mp hF f (allForms_mem f)
    rw [hmf] at this
    exact absurd rfl this
  | some g =>
    have hmg0 := List.find?_some hF
    have hmg : matchesForm g (W.spec.encode x) = true := hmg0
    have hgm := (matchesForm_iff g _).1 hmg
    obtain ⟨Wg, hWg⟩ : ∃ Wg, inv g = some Wg := by
      by_cases hex : g ∈ Std.Cycle.excludedForms
      · have hg : g = fsqrtForm := by
          simpa [Std.Cycle.excludedForms, fsqrtForm] using hex
        have hdis := List.all_eq_true.mp fsqrt_disjoint_all f (allForms_mem f)
        simp only [Bool.or_eq_true] at hdis
        rcases hdis with hfs | hdisj
        · have hf := eq_fsqrt_of_isFsqrt hfs
          subst hg
          subst hf
          exact ⟨W, hinv⟩
        · subst hg
          exact absurd ⟨hmg, hmf⟩ (formsDisjoint_sound hdisj (W.spec.encode x))
      · exact Option.isSome_iff_exists.mp (htot g hex)
    refine ⟨⟨g, Wg, hWg, Classical.choose (Wg.spec.encode_onto _ hgm.1 hgm.2)⟩, ?_⟩
    unfold classify
    rw [hfind, hF]
    dsimp only
    split
    · rename_i hnone
      rw [hWg] at hnone
      cases hnone
    · rename_i W' hW'
      have hWeq : W' = Wg := Option.some.inj (hW'.symm.trans hWg)
      subst hWeq
      split
      · rfl
      · rename_i hneg
        exact absurd hgm hneg

end

end IsaWitness.Std.Cycle.Proof
