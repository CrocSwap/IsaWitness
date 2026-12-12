/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3WitnessedFull
import all IsaWitness.Std.Cycle.Proof.S7Complete
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Base.Inventory.Defs
public import IsaWitness.Std.Cycle.AllForms

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.Cycle.Proof

/-- A classifier pair cannot start at the one excluded form: both forms
match the same word, and the second has a strictly larger SEE index. -/
theorem retrySource_full {w : BitVec 32} {k j : Form}
    (first : classifyForm w = some k)
    (above : classifyFormAbove k.seeIndex w = some j) :
    (fullInventory k).isSome = true := by
  apply fullInventory_total
  intro hex
  have he : k = fsqrtForm := by simpa [excludedForms, fsqrtForm] using hex
  subst k
  have hm := List.find?_some first
  have ha := List.find?_some above
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hd := List.all_eq_true.mp fsqrt_disjoint_all j (allForms_mem j)
  simp only [Bool.or_eq_true] at hd
  rcases hd with h | h
  · have eq := eq_fsqrt_of_isFsqrt h
    subst j
    exact Int.lt_irrefl _ ha.1
  · exact formsDisjoint_sound h w ⟨hm, ha.2⟩

end
end IsaWitness.Std.RegistryV2.Bind
