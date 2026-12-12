/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.RangeValueImage

/-! # D369/A25: exact value on two consecutive store ranges with distinct source values

Two consecutive ranges, the first of `a` bytes holding `v1` and the second holding `v2`, are one range holding
the packed value `v2 ++ v1` (`packed_byte`). So a cut over a contiguous store list whose `i`-th write carries byte
`i` of `v1` for `i < a` and byte `i - a` of `v2` after reads, inside `[start, start + n)`, the matching byte of
`v1` or `v2`, and the old value outside (`pair_range_image`, V3: `pair_range_imageV3`). For the pair store list
`[a, b]` the two ranges' bytes are distinct (`pair_ranges_nodup`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

variable {s t : State} {start n : Nat} {ns : List Nat} {W : List (BitVec 64 × BitVec 8)}

theorem packed_byte {a M2 : Nat} (v1 : BitVec (8 * a)) (v2 : BitVec M2) (i : Nat) :
    (BitVec.append v2 v1).extractLsb' (8 * i) 8 =
      if i < a then v1.extractLsb' (8 * i) 8 else v2.extractLsb' (8 * (i - a)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hi : i < a
  · rw [ite_cond_eq_true _ _ (eq_true hi)]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.append_eq]
    simp [hj, show 8 * i + j < 8 * a by omega]
  · rw [ite_cond_eq_false _ _ (eq_false hi)]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.append_eq]
    simp [hj, show ¬ (8 * i + j < 8 * a) by omega, show 8 * i + j - 8 * a = 8 * (i - a) + j by omega]

/-- **Exact value on two consecutive ranges.** -/
theorem pair_range_image {a M2 : Nat} {v1 : BitVec (8 * a)} {v2 : BitVec M2} (hs : start < 2 ^ 64)
    (fit : start + ns.sum ≤ 2 ^ 64) (h : MemFaultCut s t (storeRanges start ns) n W)
    (hval : W.map (·.2) = (List.range n).map fun i =>
      if i < a then v1.extractLsb' (8 * i) 8 else v2.extractLsb' (8 * (i - a)) 8)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then
      b = (if q.toNat - start < a then v1.extractLsb' (8 * (q.toNat - start)) 8
        else v2.extractLsb' (8 * (q.toNat - start - a)) 8)
    else Translate.el0ReadByte? s q = some b := by
  have hval' : W.map (·.2) = (List.range n).map fun i => (BitVec.append v2 v1).extractLsb' (8 * i) 8 := by
    rw [hval]
    simp only [packed_byte]
  have r := range_value_image hs fit h hval' q hq b hb
  rw [packed_byte] at r
  exact r

theorem pair_range_imageV3 {a M2 : Nat} {v1 : BitVec (8 * a)} {v2 : BitVec M2} (hs : start < 2 ^ 64)
    (fit : start + ns.sum ≤ 2 ^ 64) (h : MemFaultCutV3 s t (storeRanges start ns) n W)
    (hval : W.map (·.2) = (List.range n).map fun i =>
      if i < a then v1.extractLsb' (8 * i) 8 else v2.extractLsb' (8 * (i - a)) 8)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then
      b = (if q.toNat - start < a then v1.extractLsb' (8 * (q.toNat - start)) 8
        else v2.extractLsb' (8 * (q.toNat - start - a)) 8)
    else Translate.el0ReadByte? s q = some b :=
  pair_range_image hs fit h.1 hval q hq b hb

/-- The pair store list's bytes are distinct when it fits in 64 bits. -/
theorem pair_ranges_nodup (start a b : Nat) (fit : start + (a + b) ≤ 2 ^ 64) :
    (accBytes (storeRanges start [a, b])).Nodup :=
  accBytes_storeRanges_nodup start [a, b] (by simpa using fit)

end
end IsaWitness.Std.Leak
