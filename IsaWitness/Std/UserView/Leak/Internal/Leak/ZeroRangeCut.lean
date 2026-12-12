/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ZeroRangeLog
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatStoreNoDup

/-! # D369/A26: cache zero ranges do not overlap across a cut

For a cache zero range of `k` chunks of `w` bytes from `start`, representable in 64 bits
(`start + k * w ≤ 2^64`):
- byte `i` is at address `start + i`, and distinct offsets give distinct addresses (`zeroRange_offset_inj`)
- the access bytes are distinct (`zeroRange_nodup`)
- for any cut `n`, no byte before the cut reappears after it (`zeroRange_cut_disjoint`)
- the cut point of a V3 cut over the range is unique (`zeroRange_cut_unique`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem sum_rep (w : Nat) : ∀ k : Nat, (List.replicate k w).sum = k * w
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ, List.sum_cons, sum_rep w k, Nat.succ_mul]; omega

public section

theorem zeroRange_offset_inj (start k w i j : Nat) (fit : start + k * w ≤ 2 ^ 64)
    (hi : i < k * w) (hj : j < k * w) (h : BitVec.ofNat 64 (start + i) = BitVec.ofNat 64 (start + j)) : i = j := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem zeroRange_bytes (start k w : Nat) :
    flatAccessBytes (storeRanges start (List.replicate k w)) =
      (List.range (k * w)).map fun i => (true, BitVec.ofNat 64 (start + i)) := by
  rw [flatAccessBytes_storeRanges_eq, sum_rep]

theorem zeroRange_nodup (start k w : Nat) (fit : start + k * w ≤ 2 ^ 64) :
    (accBytes (storeRanges start (List.replicate k w))).Nodup :=
  accBytes_storeRanges_nodup start _ (by rw [sum_rep]; exact fit)

theorem zeroRange_cut_disjoint (start k w n : Nat) (fit : start + k * w ≤ 2 ^ 64) :
    ∀ b ∈ (accBytes (storeRanges start (List.replicate k w))).take n,
      b ∉ (accBytes (storeRanges start (List.replicate k w))).drop n := by
  have nd := zeroRange_nodup start k w fit
  rw [← List.take_append_drop n (accBytes (storeRanges start (List.replicate k w)))] at nd
  intro b hb hd
  exact (List.nodup_append.mp nd).2.2 b hb b hd rfl

theorem zeroRange_cut_unique {s t : State} {start k w n m : Nat} {W V : List (BitVec 64 × BitVec 8)}
    (fit : start + k * w ≤ 2 ^ 64)
    (h1 : MemFaultCutV3 s t (storeRanges start (List.replicate k w)) n W)
    (h2 : MemFaultCutV3 s t (storeRanges start (List.replicate k w)) m V) : n = m :=
  h1.cut_unique (zeroRange_nodup start k w fit) h2

end
end IsaWitness.Std.Leak
