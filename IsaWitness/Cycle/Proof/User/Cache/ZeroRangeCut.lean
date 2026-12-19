/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroRangeLog

@[expose] public section

/-! # User Lane L3B (`M7 DcZvaV3`): `ZeroRangeCut` — injectivity & cut disjointness -/

namespace IsaWitness.Cycle.Proof.User.Cache
open IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem zeroRange_offset_inj (start k w i j : Nat) (fit : start + k * w ≤ 2 ^ 64)
    (hi : i < k * w) (hj : j < k * w)
    (h : BitVec.ofNat 64 (start + i) = BitVec.ofNat 64 (start + j)) : i = j := by
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem zeroRange_bytes (start k w : Nat) :
    flatAccessBytes (storeRanges start (List.replicate k w)) =
      (List.range (k * w)).map fun i => (true, BitVec.ofNat 64 (start + i)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k * w
  · rw [storeRanges_index start (List.replicate k w) i (by rw [sum_replicate]; exact hi),
      List.getElem?_map, List.getElem?_range hi]
    rfl
  · have hge : k * w ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by rw [storeRanges_length, sum_replicate]; exact hge),
      List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact hge)]
    rfl

theorem zeroRange_nodup (start k w : Nat) (fit : start + k * w ≤ 2 ^ 64) :
    (flatAccessBytes (storeRanges start (List.replicate k w))).Nodup := by
  rw [zeroRange_bytes, List.Nodup, List.pairwise_map]
  exact List.nodup_range.imp_of_mem fun {i j} hi hj hne heq =>
    hne (zeroRange_offset_inj start k w i j fit (List.mem_range.mp hi) (List.mem_range.mp hj)
      (Prod.mk.inj heq).2)

theorem zeroRange_cut_disjoint (start k w n : Nat) (fit : start + k * w ≤ 2 ^ 64) :
    ∀ b ∈ (flatAccessBytes (storeRanges start (List.replicate k w))).take n,
      b ∉ (flatAccessBytes (storeRanges start (List.replicate k w))).drop n := by
  have nd := zeroRange_nodup start k w fit
  rw [← List.take_append_drop n (flatAccessBytes (storeRanges start (List.replicate k w)))] at nd
  intro b hb hd
  exact (List.nodup_append.mp nd).2.2 b hb b hd rfl

end IsaWitness.Cycle.Proof.User.Cache
