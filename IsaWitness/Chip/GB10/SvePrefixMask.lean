/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteNoDup
public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Every bit through any completed index is determined by the prefix. -/
theorem sve_prefix_mask {n : Nat} {active : Nat → Bool} {done : List Nat}
    (pre : done <+: ((List.range' 0 n).filter active))
    {j : Nat} (seen : j ∈ done) {i : Nat} (le : i ≤ j) :
    i ∈ done ↔ active i = true := by
  have lt : j < n := by simpa using (List.mem_filter.mp (pre.subset seen)).1
  refine ⟨fun mem => (List.mem_filter.mp (pre.subset mem)).2,?_⟩
  intro bit
  have h : i < n := Nat.lt_of_le_of_lt le lt
  have mem : i ∈ ((List.range' 0 n).filter active) :=
    List.mem_filter.mpr ⟨by simpa using h,bit⟩
  have sorted : ((List.range' 0 n).filter active).Pairwise (· < ·) :=
    (List.pairwise_lt_range' 1).filter active
  obtain ⟨rest,eq⟩ := pre
  rw [← eq] at mem sorted
  rcases List.mem_append.mp mem with yes | no
  · exact yes
  exact False.elim (Nat.not_lt_of_ge le ((List.pairwise_append.mp sorted).2.2 j seen i no))

end IsaWitness.Chip.GB10
end
