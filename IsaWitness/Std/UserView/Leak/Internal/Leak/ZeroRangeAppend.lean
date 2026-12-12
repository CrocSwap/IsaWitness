/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ZeroPrefixImage
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ZeroRangeCut

/-! # D369/A25: zero range prefix image across two contiguous ranges

The zero prefix image holds for any contiguous store list (`zero_prefix_imageG`), in particular two zero ranges
back to back: `k1` chunks of `w1` bytes from `start`, then `k2` chunks of `w2` bytes from `start + k1 * w1`
(`zero_append_image`). The pieces:
- log composition: the two zero logs concatenate to one (`zeroLog_append`)
- the two ranges' access bytes are disjoint and jointly distinct (`zeroRange_append_disjoint`)
- a cut over the concatenation committing only zeros committed the zero log of its length (`zeroCut_writesG`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem sum_rep (w : Nat) : ∀ k : Nat, (List.replicate k w).sum = k * w
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ, List.sum_cons, sum_rep w k, Nat.succ_mul]; omega

private theorem eq_of_map_zero : ∀ (W V : List (BitVec 64 × BitVec 8)), (∀ x ∈ W, x.2 = 0) → (∀ x ∈ V, x.2 = 0) →
    W.map (fun x => some x.1.toNat) = V.map (fun x => some x.1.toNat) → W = V
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | a :: W, [], _, _, h => by simp at h
  | a :: W, b :: V, hW, hV, h => by
    simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
    have ha := hW a (List.mem_cons_self ..)
    have hb := hV b (List.mem_cons_self ..)
    have e : a = b := Prod.ext (BitVec.eq_of_toNat_eq h.1) (ha.trans hb.symm)
    rw [e, eq_of_map_zero W V (fun x hx => hW x (List.mem_cons_of_mem _ hx))
      (fun x hx => hV x (List.mem_cons_of_mem _ hx)) h.2]

public section

variable {s t : State} {n : Nat} {W : List (BitVec 64 × BitVec 8)}

theorem zeroLog_orderG {M : Nat} (start : Nat) (ns : List Nat) :
    (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) ns.sum).map (fun x => some x.1.toNat) =
      writeVAs (accBytes (storeRanges start ns)) := by
  rw [writeVAs_of_writes (accBytes_storeRanges_writes start _), accBytes_flat,
    flatAccessBytes_storeRanges_eq, byteWrites_zero_eq]
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [BitVec.ofNat_add]

theorem storeRanges_accLen (start : Nat) (ns : List Nat) : (accBytes (storeRanges start ns)).length = ns.sum := by
  rw [accBytes_flat, List.length_map, flatAccessBytes_storeRanges_eq, List.length_map, List.length_range]

theorem zeroCut_writesG {M : Nat} {start : Nat} {ns : List Nat} (h : MemFaultCut s t (storeRanges start ns) n W)
    (hz : ∀ x ∈ W, x.2 = 0) : W = byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n := by
  have hlen : n ≤ ns.sum := storeRanges_accLen start ns ▸ h.len
  have o := h.order
  have hA := accBytes_storeRanges_writes start ns
  rw [writeVAs_of_writes (fun b hb => hA b (List.mem_of_mem_take hb)), List.map_take,
    ← writeVAs_of_writes hA, ← zeroLog_orderG (M := M), ← List.map_take] at o
  have ht : (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) ns.sum).take n =
      byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n := by
    rw [byteWrites_zero_eq, byteWrites_zero_eq, ← List.map_take, List.take_range, Nat.min_eq_left hlen]
  rw [ht] at o
  refine eq_of_map_zero _ _ hz ?_ o
  intro x hx
  rw [byteWrites_zero_eq] at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rfl

/-- **Zero prefix image, any contiguous store list.** -/
theorem zero_prefix_imageG {start : Nat} {ns : List Nat} (hs : start < 2 ^ 64) (fit : start + ns.sum ≤ 2 ^ 64)
    (h : MemFaultCut s t (storeRanges start ns) n W) (hz : ∀ x ∈ W, x.2 = 0)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else Translate.el0ReadByte? s q = some b := by
  have hlen : n ≤ ns.sum := storeRanges_accLen start ns ▸ h.len
  have f := h.frame q hq b hb
  have hst : (BitVec.ofNat 64 start).toNat = start := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  rw [zeroCut_writesG (M := 8) h hz, lastWrite_zeroLog _ _ _ (by rw [hst]; omega), hst] at f
  by_cases hc : start ≤ q.toNat ∧ q.toNat < start + n
  · rw [ite_cond_eq_true _ _ (eq_true hc)] at f ⊢
    exact f.symm
  · rw [ite_cond_eq_false _ _ (eq_false hc)] at f ⊢
    exact f

/-- **Log composition**: the zero logs of two contiguous ranges concatenate to one zero log. -/
theorem zeroLog_append {M : Nat} (va : BitVec 64) (a b : Nat) :
    byteWrites va (0 : BitVec M) a ++ byteWrites (va + BitVec.ofNat 64 a) (0 : BitVec M) b =
      byteWrites va (0 : BitVec M) (a + b) := by
  rw [byteWrites_zero_eq, byteWrites_zero_eq, byteWrites_zero_eq, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [BitVec.ofNat_add, BitVec.add_assoc]

/-- **Arithmetic disjointness**: the two ranges' bytes are jointly distinct, so no byte of the first range
is a byte of the second. -/
theorem zeroRange_append_disjoint (start k1 w1 k2 w2 : Nat) (fit : start + (k1 * w1 + k2 * w2) ≤ 2 ^ 64) :
    (accBytes (storeRanges start (List.replicate k1 w1 ++ List.replicate k2 w2))).Nodup ∧
      ∀ x ∈ accBytes (storeRanges start (List.replicate k1 w1)),
        x ∉ accBytes (storeRanges (start + k1 * w1) (List.replicate k2 w2)) := by
  have fit' : start + (List.replicate k1 w1 ++ List.replicate k2 w2).sum ≤ 2 ^ 64 := by
    rw [List.sum_append, sum_rep, sum_rep]; exact fit
  have nd := accBytes_storeRanges_nodup start _ fit'
  refine ⟨nd, ?_⟩
  rw [← storeRanges_append, sum_rep, accBytes_split] at nd
  intro x hx hy
  exact (List.nodup_append.mp nd).2.2 x hx x hy rfl

/-- **Two contiguous zero ranges**: a cut over both committing only zeros reads `0` in `[start, start + n)` and
the old value elsewhere. -/
theorem zero_append_image {start k1 w1 k2 w2 : Nat} (hs : start < 2 ^ 64)
    (fit : start + (k1 * w1 + k2 * w2) ≤ 2 ^ 64)
    (h : MemFaultCut s t (storeRanges start (List.replicate k1 w1) ++
      storeRanges (start + k1 * w1) (List.replicate k2 w2)) n W) (hz : ∀ x ∈ W, x.2 = 0)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else Translate.el0ReadByte? s q = some b := by
  rw [show start + k1 * w1 = start + (List.replicate k1 w1).sum by rw [sum_rep], storeRanges_append] at h
  exact zero_prefix_imageG hs (by rw [List.sum_append, sum_rep, sum_rep]; exact fit) h hz q hq b hb

theorem zero_append_imageV3 {start k1 w1 k2 w2 : Nat} (hs : start < 2 ^ 64)
    (fit : start + (k1 * w1 + k2 * w2) ≤ 2 ^ 64)
    (h : MemFaultCutV3 s t (storeRanges start (List.replicate k1 w1) ++
      storeRanges (start + k1 * w1) (List.replicate k2 w2)) n W) (hz : ∀ x ∈ W, x.2 = 0)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else Translate.el0ReadByte? s q = some b :=
  zero_append_image hs fit h.1 hz q hq b hb

end
end IsaWitness.Std.Leak
