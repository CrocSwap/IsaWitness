/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullMask
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

public theorem sve_fifteen_mask {n : Nat} {active : Nat → Bool} {done : List Nat}
    (bound : n ≤ 16) (pre : done <+: ((List.range' 0 n).filter active))
    (count : done.length = 15) (short : done.length < ((List.range' 0 n).filter active).length) :
    n = 16 ∧ (∀ i : Nat, i < 16 → active i = true) ∧ done = List.range' 0 15 := by
  have le := List.length_filter_le active (List.range' 0 n)
  rw [List.length_range'] at le
  obtain ⟨size,bits,all⟩ := sve_full_mask (active := active) bound (by omega)
  rw [all] at pre
  have eq := List.prefix_iff_eq_take.mp pre
  rw [count] at eq
  exact ⟨size,bits,eq⟩

end IsaWitness.Chip.GB10
