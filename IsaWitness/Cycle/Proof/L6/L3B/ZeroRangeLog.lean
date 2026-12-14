/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.FlatStoreRanges

@[expose] public section

/-! # L6 Lane L3B (`M7 DcZvaV3`): `ZeroRangeLog` — zero-byte write log of contiguous stores -/

namespace IsaWitness.Cycle.Proof.L6.L3B
open IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

/-- The `n` little-endian bytes written at `va, va+1, ..., va+n-1` from value `v`. -/
def byteWrites {m : Nat} (va : BitVec 64) (v : BitVec m) (n : Nat) :
    List (BitVec 64 × BitVec 8) :=
  (List.range n).map fun i => (va + BitVec.ofNat 64 i, v.extractLsb' (8 * i) 8)

/-- Last written byte at virtual address `q` in a write log `W`. -/
def lastWrite (W : List (BitVec 64 × BitVec 8)) (q : BitVec 64) : Option (BitVec 8) :=
  (W.reverse.find? fun p => p.1 == q).map Prod.snd

theorem sum_replicate (k w : Nat) : (List.replicate k w).sum = k * w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem extractLsb'_zero_byte {m : Nat} (a : Nat) : (0 : BitVec m).extractLsb' a 8 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp

theorem byteWrites_zero_eq {m : Nat} (va : BitVec 64) (n : Nat) :
    byteWrites va (0 : BitVec m) n =
      (List.range n).map fun i => (va + BitVec.ofNat 64 i, (0 : BitVec 8)) := by
  simp only [byteWrites, extractLsb'_zero_byte]

/-- **Chunk logs concatenate** to the whole zero log. -/
theorem zeroChunks_log {mw M : Nat} (va : BitVec 64) (w : Nat) : ∀ k : Nat,
    (List.range k).flatMap
      (fun j => byteWrites (va + BitVec.ofNat 64 (j * w)) (0 : BitVec mw) w) =
        byteWrites va (0 : BitVec M) (k * w)
  | 0 => by simp [byteWrites]
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, zeroChunks_log (mw := mw) (M := M) va w k,
      List.flatMap_singleton, show (k + 1) * w = k * w + w by rw [Nat.succ_mul]]
    simp only [byteWrites_zero_eq, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, BitVec.add_assoc, BitVec.ofNat_add]

/-- Every entry in a zero `byteWrites` log writes `0#8`. -/
theorem mem_byteWrites_zero {M : Nat} {va : BitVec 64} {n : Nat} {p : BitVec 64 × BitVec 8}
    (hp : p ∈ byteWrites va (0 : BitVec M) n) : p.2 = 0 := by
  rw [byteWrites_zero_eq, List.mem_map] at hp
  obtain ⟨_, _, rfl⟩ := hp
  rfl

/-- Addresses of a zero log over `storeRanges start ns` match `flatAccessBytes` in order. -/
theorem zeroLog_orderG {M : Nat} (start : Nat) (ns : List Nat) :
    (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) ns.sum).map (fun x => (true, x.1)) =
      flatAccessBytes (storeRanges start ns) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, byteWrites_zero_eq, List.getElem?_map]
  by_cases hi : i < ns.sum
  · rw [List.getElem?_range hi, storeRanges_index start ns i hi]
    simp only [Option.map_some, BitVec.ofNat_add]
  · have hge : ns.sum ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact hge), Option.map_none,
      Option.map_none,
      List.getElem?_eq_none (by rw [storeRanges_length]; exact hge)]

/-- Specialized `zeroLog_order` for `k` chunks of `w` bytes. -/
theorem zeroLog_order {M : Nat} (start k w : Nat) :
    (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) (k * w)).map (fun x => (true, x.1)) =
      flatAccessBytes (storeRanges start (List.replicate k w)) := by
  have h := zeroLog_orderG (M := M) start (List.replicate k w)
  rwa [sum_replicate] at h

end IsaWitness.Cycle.Proof.L6.L3B
