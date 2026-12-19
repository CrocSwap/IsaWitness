/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FlatStoreRanges

@[expose] public section

/-! # L3A (M5): `FlatStoreCut` — membership and disjointness for contiguous store ranges -/

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem storeRanges_mem_iff (start : Nat) (ns : List Nat) (x : Bool × BitVec 64) :
    x ∈ flatAccessBytes (storeRanges start ns) ↔
    ∃ i < ns.sum, x = (true, BitVec.ofNat 64 (start + i)) := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hl := storeRanges_length start ns
    have hi' : i < ns.sum := by omega
    have e := (List.getElem?_eq_getElem hi).symm.trans (storeRanges_index start ns i hi')
    exact ⟨i, hi', Option.some.inj e⟩
  · rintro ⟨i, hi, rfl⟩
    have hl := storeRanges_length start ns
    have hi' : i < (flatAccessBytes (storeRanges start ns)).length := by omega
    have e := (List.getElem?_eq_getElem hi').symm.trans (storeRanges_index start ns i hi)
    rw [← Option.some.inj e]
    exact List.getElem_mem hi'

theorem storeRanges_disjoint_of_lt {s1 s2 : Nat} {ns1 ns2 : List Nat}
    (hlt : s1 + ns1.sum ≤ s2) (hfit : s2 + ns2.sum ≤ 2 ^ 64) (q : BitVec 64) :
    (true, q) ∈ flatAccessBytes (storeRanges s1 ns1) →
    (true, q) ∉ flatAccessBytes (storeRanges s2 ns2) := by
  rw [storeRanges_mem_iff, storeRanges_mem_iff]
  rintro ⟨i, hi, h1⟩ ⟨j, hj, h2⟩
  have heq := (congrArg (fun p : Bool × BitVec 64 => p.2.toNat) (h1.symm.trans h2))
  simp only [BitVec.toNat_ofNat] at heq
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  omega

end IsaWitness.Cycle.Proof.User.Translation
