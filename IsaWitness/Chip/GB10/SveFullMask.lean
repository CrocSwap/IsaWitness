/- SPDX-License-Identifier: Apache-2.0 -/
module
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

public theorem sve_full_mask {n : Nat} {active : Nat → Bool}
    (bound : n ≤ 16) (full : ((List.range' 0 n).filter active).length = 16) :
    n = 16 ∧ (∀ i : Nat, i < 16 → active i = true) ∧
    (List.range' 0 n).filter active = List.range' 0 16 := by
  have le := List.length_filter_le active (List.range' 0 n)
  rw [full,List.length_range'] at le
  have eq : n = 16 := Nat.le_antisymm bound le
  subst n
  have allOn := List.length_filter_eq_length_iff.mp (full.trans (List.length_range'.symm))
  exact ⟨rfl,fun i hi => allOn i (by simpa using hi),List.filter_eq_self.mpr allOn⟩

end IsaWitness.Chip.GB10
