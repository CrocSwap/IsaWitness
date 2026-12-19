/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserDcZvaRanges

/-! # User Lane L3B (`#100` `ZeroRangeLog`): ordered zero-byte write log and exact `lastWrite` -/

@[expose] public section
open IsaWitness.Cycle.Proof.User.Translation IsaWitness.Cycle.Proof.User.Cache

namespace IsaWitness.Release.Export.UserZeroRangeLogClosed
set_option autoImplicit false

/-- **Last write of the zero log**: `some 0#8` inside `[va, va + n)`, `none` outside. -/
theorem lastWrite_zeroLog {M : Nat} (va q : BitVec 64) (n : Nat)
    (fit : va.toNat + n ≤ 2 ^ 64) :
    lastWrite (byteWrites va (0 : BitVec M) n) q =
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then some 0 else none := by
  unfold lastWrite
  rw [byteWrites_zero_eq, ← List.map_reverse]
  split
  · next h =>
    have hmem : q.toNat - va.toNat ∈ (List.range n).reverse := by
      rw [List.mem_reverse, List.mem_range]; omega
    have hpred : ∃ p ∈ ((List.range n).reverse.map fun i =>
        (va + BitVec.ofNat 64 i, (0 : BitVec 8))), (p.1 == q) = true := by
      refine ⟨(va + BitVec.ofNat 64 (q.toNat - va.toNat), 0),
        List.mem_map.mpr ⟨q.toNat - va.toNat, hmem, rfl⟩, ?_⟩
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hq : q.toNat < 2 ^ 64 := q.isLt
      omega
    cases hf : (((List.range n).reverse.map fun i =>
        (va + BitVec.ofNat 64 i, (0 : BitVec 8))).find? fun p => p.1 == q) with
    | none =>
      obtain ⟨p, hp, hpt⟩ := hpred
      exact absurd (List.find?_eq_none.mp hf p hp) (by simp [hpt])
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      rw [List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      rfl
  · next h =>
    have hnone : (((List.range n).reverse.map fun i =>
        (va + BitVec.ofNat 64 i, (0 : BitVec 8))).find? fun p => p.1 == q) = none := by
      rw [List.find?_eq_none]
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      rw [List.mem_reverse, List.mem_range] at hi
      simp only [beq_iff_eq]
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
      have hq : q.toNat < 2 ^ 64 := q.isLt
      have hva : va.toNat < 2 ^ 64 := va.isLt
      omega
    rw [hnone]; rfl

/-- **D1210 `ZeroRangeLog` (Row 100)**: exact ordered zero-byte write log for `k` chunks of
width `w` together with `lastWrite` for every address. -/
theorem zeroRangeLog_complete {M : Nat} (start k w : Nat)
    (hstart : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64) :
    (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) (k * w)).map (fun x => (true, x.1)) =
      flatAccessBytes (storeRanges start (List.replicate k w)) ∧
    ∀ q : BitVec 64, lastWrite (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) (k * w)) q =
      if start ≤ q.toNat ∧ q.toNat < start + k * w then some 0 else none := by
  have hs : (BitVec.ofNat 64 start).toNat = start := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 64)]
  refine ⟨zeroLog_order start k w, fun q => ?_⟩
  simpa only [hs] using lastWrite_zeroLog (M := M) (BitVec.ofNat 64 start) q (k * w) (by omega)

end IsaWitness.Release.Export.UserZeroRangeLogClosed
end
