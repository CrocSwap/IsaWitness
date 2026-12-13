/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Cycle.Proof.AllForms

/-!
# Every retry target is witnessed (D739 stream C, lane-c; port of v10 `S3WitnessedFull`)

v10 proved this for the generated table `fullInventory`. Here it is stated for any inventory that
witnesses every form outside `excludedForms` (`htot`); Release discharges `htot` from the Forms
instance (`Instance.supported`).
-/

set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Cycle.Proof.AllForms
open IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof

public section

/-- The only unsupported form is disjoint from every other form. It cannot
match the same word at a strictly higher SEE index than the first match. -/
theorem retryTarget_full (inv : InventoryWitnesses)
    (htot : ∀ g, g ∉ excludedForms → (inv g).isSome) {w : BitVec 32} {f₀ f : Form}
    (first : classifyForm w = some f₀)
    (above : classifyFormAbove f₀.seeIndex w = some f) :
    (inv f).isSome = true := by
  apply htot
  intro hex
  have he : f = fsqrtForm := by simpa [excludedForms, fsqrtForm] using hex
  subst f
  have hm := List.find?_some first
  have ha := List.find?_some above
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hd := List.all_eq_true.mp fsqrt_disjoint_all f₀ (allForms_mem f₀)
  simp only [Bool.or_eq_true] at hd
  rcases hd with h | h
  · have eq := eq_fsqrt_of_isFsqrt h
    subst f₀
    exact (Int.lt_irrefl _ ha.1)
  · exact formsDisjoint_sound h w ⟨ha.2, hm⟩

/-- Every existing retry target has a witness, independently of the fetch path. -/
theorem witnessedRetry_full (inv : InventoryWitnesses)
    (htot : ∀ g, g ∉ excludedForms → (inv g).isSome)
    (s : State) (c : Translate.Cfg) (acc : IsaWitness.ModelIface.Model.AccessDescriptor) :
    WitnessedRetry inv s c acc := by
  intro alt _ pa a g p _ f₀ f first above
  exact retryTarget_full inv htot first above

end

end IsaWitness.Std.Cycle.Proof
