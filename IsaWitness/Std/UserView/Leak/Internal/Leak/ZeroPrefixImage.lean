/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ZeroRangeLog
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs

/-! # D369/A26: the exact partial zero image at a prefix cutoff

A fault cut over a cache zero range (`storeRanges start (replicate k w)`, representable in 64 bits) that
performed its first `n` bytes and committed only zero values committed exactly the zero write log of length
`n` (`zeroCut_writes`). So after the cut, an EL0-readable byte below `2^55` reads `0` inside
`[start, start + n)` and its old value outside (`zero_prefix_image`, V3: `zero_prefix_imageV3`). No byte repeats,
so no separation premise is needed. -/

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

variable {s t : State} {start k w n : Nat} {W : List (BitVec 64 × BitVec 8)}

theorem zeroRange_accLen (start k w : Nat) :
    (accBytes (storeRanges start (List.replicate k w))).length = k * w := by
  rw [accBytes_flat, List.length_map, flatAccessBytes_storeRanges_eq, List.length_map, List.length_range, sum_rep]

/-- **The committed writes are the zero log prefix.** -/
theorem zeroCut_writes {M : Nat} (h : MemFaultCut s t (storeRanges start (List.replicate k w)) n W)
    (hz : ∀ x ∈ W, x.2 = 0) : W = byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n := by
  have hlen : n ≤ k * w := zeroRange_accLen start k w ▸ h.len
  have o := h.order
  have hA := accBytes_storeRanges_writes start (List.replicate k w)
  rw [writeVAs_of_writes (fun b hb => hA b (List.mem_of_mem_take hb)), List.map_take,
    ← writeVAs_of_writes hA, ← zeroLog_order (M := M), ← List.map_take] at o
  have ht : (byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) (k * w)).take n =
      byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n := by
    rw [byteWrites_zero_eq, byteWrites_zero_eq, ← List.map_take, List.take_range, Nat.min_eq_left hlen]
  rw [ht] at o
  refine eq_of_map_zero _ _ hz ?_ o
  intro x hx
  rw [byteWrites_zero_eq] at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rfl

/-- **Exact partial zero image**: after the cut, a readable byte is `0` inside `[start, start + n)` and its old
value outside. -/
theorem zero_prefix_image (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : MemFaultCut s t (storeRanges start (List.replicate k w)) n W) (hz : ∀ x ∈ W, x.2 = 0)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else Translate.el0ReadByte? s q = some b := by
  have hlen : n ≤ k * w := zeroRange_accLen start k w ▸ h.len
  have f := h.frame q hq b hb
  have hst : (BitVec.ofNat 64 start).toNat = start := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  rw [zeroCut_writes (M := 8) h hz, lastWrite_zeroLog _ _ _ (by rw [hst]; omega), hst] at f
  by_cases hc : start ≤ q.toNat ∧ q.toNat < start + n
  · rw [ite_cond_eq_true _ _ (eq_true hc)] at f ⊢
    exact f.symm
  · rw [ite_cond_eq_false _ _ (eq_false hc)] at f ⊢
    exact f

theorem zero_prefix_imageV3 (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : MemFaultCutV3 s t (storeRanges start (List.replicate k w)) n W) (hz : ∀ x ∈ W, x.2 = 0)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : Translate.el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else Translate.el0ReadByte? s q = some b :=
  zero_prefix_image hs fit h.1 hz q hq b hb

end
end IsaWitness.Std.Leak
