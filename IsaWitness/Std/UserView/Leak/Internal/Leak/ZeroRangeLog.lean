/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.AppendStoreRanges
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutBytes

/-! # D369/A26: the zero-byte write log of a contiguous fixed-width store list

Consider `k` stores of `w` zero bytes each, from `start`:
- the chunk logs concatenate, in order, to `byteWrites start 0 (k*w)` (`zeroChunks_log`)
- the last write at every address of the range is `0`, and there is none outside it (`lastWrite_zeroLog`)
- the log's addresses are exactly the write addresses of `storeRanges start (replicate k w)` in flat order
  (`zeroLog_order`), as the order clause of a cut requires -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem sum_replicate' (k w : Nat) : (List.replicate k w).sum = k * w := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

public section

theorem extractLsb'_zero_byte {m : Nat} (a : Nat) : (0 : BitVec m).extractLsb' a 8 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp

theorem byteWrites_zero_eq {m : Nat} (va : BitVec 64) (n : Nat) :
    byteWrites va (0 : BitVec m) n = (List.range n).map fun i => (va + BitVec.ofNat 64 i, (0 : BitVec 8)) := by
  simp only [byteWrites, extractLsb'_zero_byte]

/-- **Chunk logs concatenate** to the whole zero log. -/
theorem zeroChunks_log {mw M : Nat} (va : BitVec 64) (w : Nat) : ∀ k : Nat,
    (List.range k).flatMap (fun j => byteWrites (va + BitVec.ofNat 64 (j * w)) (0 : BitVec mw) w) =
      byteWrites va (0 : BitVec M) (k * w)
  | 0 => by simp [byteWrites]
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, zeroChunks_log (mw := mw) (M := M) va w k, List.flatMap_singleton,
      show (k + 1) * w = k * w + w by rw [Nat.succ_mul]]
    simp only [byteWrites_zero_eq, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, BitVec.add_assoc, BitVec.ofNat_add]

/-- **Last write of the zero log**: `0` inside the range, none outside. -/
theorem lastWrite_zeroLog {M : Nat} (va q : BitVec 64) (n : Nat) (fit : va.toNat + n ≤ 2 ^ 64) :
    lastWrite (byteWrites va (0 : BitVec M) n) q =
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then some 0 else none := by
  rw [lastWrite_byteWrites va _ q n fit, extractLsb'_zero_byte]

theorem flatAccessBytes_storeRanges_eq (start : Nat) (ns : List Nat) :
    flatAccessBytes (storeRanges start ns) =
      (List.range ns.sum).map fun i => (true, BitVec.ofNat 64 (start + i)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < ns.sum
  · rw [storeRanges_index start ns i hi, List.getElem?_map, List.getElem?_range hi]
    rfl
  · rw [List.getElem?_eq_none (by rw [storeRanges_length]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- **Order**: the zero log's addresses are the flat write addresses of the store list. -/
theorem zeroLog_order {M : Nat} (start k w : Nat) :
    (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) (k * w)).map (fun x => some x.1.toNat) =
      writeVAs (accBytes (storeRanges start (List.replicate k w))) := by
  rw [writeVAs_of_writes (accBytes_storeRanges_writes start _), accBytes_flat,
    flatAccessBytes_storeRanges_eq, sum_replicate', byteWrites_zero_eq]
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [BitVec.ofNat_add]

end
end IsaWitness.Std.Leak
