/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FlatStoreRanges

@[expose] public section
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem storeRanges_before {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2 ^ 64) (n i : Nat) (hi : i < ns.sum) :
    (true, BitVec.ofNat 64 (start + i)) ∈ (flatAccessBytes (storeRanges start ns)).take n ↔
      i < n := by
  have eq := storeRanges_index start ns i hi
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hn
    apply storeRanges_separated pos fit n _ h
    apply List.mem_of_getElem? (i := i - n)
    rw [List.getElem?_drop, show n + (i - n) = i by omega, eq]
  · intro h
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_take, ite_eq_left h, eq]

theorem storeRanges_after {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2 ^ 64) (n i : Nat) (hi : i < ns.sum) :
    (true, BitVec.ofNat 64 (start + i)) ∈ (flatAccessBytes (storeRanges start ns)).drop n ↔
      n ≤ i := by
  have eq := storeRanges_index start ns i hi
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    exact storeRanges_separated pos fit n _
      ((storeRanges_before pos fit n i hi).mpr hlt) h
  · intro h
    apply List.mem_of_getElem? (i := i - n)
    rw [List.getElem?_drop, show n + (i - n) = i by omega, eq]

end IsaWitness.Cycle.Proof.User.Translation
