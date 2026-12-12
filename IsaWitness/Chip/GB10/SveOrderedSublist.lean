/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRelativeOrder
public section
namespace IsaWitness.Chip.GB10
open scoped List
set_option autoImplicit false

theorem sve_ordered_sublist {xs : List Nat} {start n : Nat}
    (ord : xs.Pairwise (· < ·)) (bound : ∀ i ∈ xs, start ≤ i ∧ i < start + n) :
    xs <+ List.range' start n := by
  induction n generalizing start xs with
  | zero =>
    cases xs with
    | nil => exact .slnil
    | cons i tail =>
      have := bound i List.mem_cons_self
      omega
  | succ n ih =>
    rw [List.range'_succ]
    cases xs with
    | nil => exact List.nil_sublist _
    | cons i tail =>
      have min := (List.pairwise_cons.mp ord).1
      by_cases e : i = start
      · subst i
        apply List.Sublist.cons_cons
        apply ih (List.pairwise_cons.mp ord).2
        intro j hj
        have := min j hj
        have h := bound j (List.mem_cons_of_mem _ hj)
        omega
      · apply List.Sublist.cons
        apply ih ord
        intro j hj
        have := bound j hj
        rcases List.mem_cons.mp hj with rfl | h
        · omega
        have := min j h
        have := bound i List.mem_cons_self
        omega

theorem sve_take_offsets {n : Nat} (le : n ≤ 16) :
    (List.range' 0 16).take n = List.range' 0 n := by
  have eq := List.range'_append_1 (s := 0) (m := n) (n := 16 - n)
  rw [Nat.add_sub_of_le le] at eq
  rw [← eq]
  exact List.take_left' (List.length_range')

end IsaWitness.Chip.GB10
end
