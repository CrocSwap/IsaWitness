/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ZeroRangeAppend

/-! # D369/A25: exact little-endian prefix image of a store-range cut with given data

A fault cut over any contiguous store list `storeRanges start ns` that performed its first `n` bytes and
committed, at write `i`, byte `i` of the data `v` (little endian) committed exactly `byteWrites (ofNat start) v n`
(`cut_writes_value`). So after the cut, an EL0-readable byte `q` below `2^55` reads byte `q - start` of `v`
inside `[start, start + n)` and its old value outside (`range_value_image`, V3: `range_value_imageV3`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

variable {s t : State} {start n : Nat} {ns : List Nat} {W : List (BitVec 64 × BitVec 8)}

/-- **The committed writes are the data log prefix.** -/
theorem cut_writes_value {M : Nat} {v : BitVec M} (h : MemFaultCut s t (storeRanges start ns) n W)
    (hval : W.map (·.2) = (List.range n).map fun i => v.extractLsb' (8 * i) 8) :
    W = byteWrites (BitVec.ofNat 64 start) v n := by
  have hlen : n ≤ ns.sum := storeRanges_accLen start ns ▸ h.len
  have o := h.order
  have hA := accBytes_storeRanges_writes start ns
  rw [writeVAs_of_writes (fun b hb => hA b (List.mem_of_mem_take hb)), List.map_take,
    ← writeVAs_of_writes hA, ← zeroLog_orderG (M := M), ← List.map_take, byteWrites_zero_eq, ← List.map_take,
    List.take_range, Nat.min_eq_left hlen, List.map_map] at o
  have hl : W.length = n := by simpa using congrArg List.length hval
  apply List.ext_getElem
  · simp [byteWrites, hl]
  · intro i h1 h2
    have ea := List.getElem_of_eq o (by simpa using h1)
    have ev := List.getElem_of_eq hval (by simpa using h1)
    simp only [List.getElem_map, List.getElem_range, Function.comp] at ea ev
    simp only [byteWrites, List.getElem_map, List.getElem_range]
    exact Prod.ext (BitVec.eq_of_toNat_eq (Option.some.inj ea)) ev

/-- **Exact little-endian prefix image.** -/
theorem range_value_image {M : Nat} {v : BitVec M} (hs : start < 2 ^ 64) (fit : start + ns.sum ≤ 2 ^ 64)
    (h : MemFaultCut s t (storeRanges start ns) n W)
    (hval : W.map (·.2) = (List.range n).map fun i => v.extractLsb' (8 * i) 8)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = v.extractLsb' (8 * (q.toNat - start)) 8
    else Translate.el0ReadByte? s q = some b := by
  have hlen : n ≤ ns.sum := storeRanges_accLen start ns ▸ h.len
  have f := h.frame q hq b hb
  have hst : (BitVec.ofNat 64 start).toNat = start := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  rw [cut_writes_value h hval, lastWrite_byteWrites _ _ _ _ (by rw [hst]; omega), hst] at f
  by_cases hc : start ≤ q.toNat ∧ q.toNat < start + n
  · rw [ite_cond_eq_true _ _ (eq_true hc)] at f ⊢
    exact f.symm
  · rw [ite_cond_eq_false _ _ (eq_false hc)] at f ⊢
    exact f

theorem range_value_imageV3 {M : Nat} {v : BitVec M} (hs : start < 2 ^ 64) (fit : start + ns.sum ≤ 2 ^ 64)
    (h : MemFaultCutV3 s t (storeRanges start ns) n W)
    (hval : W.map (·.2) = (List.range n).map fun i => v.extractLsb' (8 * i) 8)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = v.extractLsb' (8 * (q.toNat - start)) 8
    else Translate.el0ReadByte? s q = some b :=
  range_value_image hs fit h.1 hval q hq b hb

end
end IsaWitness.Std.Leak
