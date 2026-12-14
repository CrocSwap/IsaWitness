/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3B.ZeroRangeAppend
public import IsaWitness.Cycle.Proof.L6.L3B.ZeroLastWrite

@[expose] public noncomputable section

/-! # L6 Lane L3B (`M7 DcZvaV3`): `ZeroPrefixImage` — partial zero image at prefix cutoff -/

namespace IsaWitness.Cycle.Proof.L6.L3B
set_option autoImplicit false

/-- Abstract prefix-cut frame relating pre-state `readS` and post-state `readT` via a committed
byte-write log `W` of length `n` over a uniform zero range `(start, k, w)`. -/
structure ZeroPrefixFrame (readS readT : BitVec 64 → Option (BitVec 8))
    (start k w n : Nat) (W : List (BitVec 64 × BitVec 8)) : Prop where
  len : n ≤ k * w
  order : W.map (fun x => (true, x.1)) =
    (L3A.flatAccessBytes (L3A.storeRanges start (List.replicate k w))).take n
  zeroVals : ∀ x ∈ W, x.2 = 0
  frame : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b : BitVec 8, readT q = some b →
    match lastWrite W q with
    | some v => b = v
    | none => readS q = some b

/-- The committed write log of a `ZeroPrefixFrame` is the zero byte log of length `n`. -/
theorem zeroCut_writes_prefix {M : Nat} {readS readT : BitVec 64 → Option (BitVec 8)}
    {start k w n : Nat} {W : List (BitVec 64 × BitVec 8)}
    (h : ZeroPrefixFrame readS readT start k w n W) :
    W = byteWrites (BitVec.ofNat 64 start) (0 : BitVec M) n := by
  have hlen : n ≤ (List.replicate k w).sum := by rw [sum_replicate]; exact h.len
  exact zeroCut_writesG start n (List.replicate k w) hlen W h.zeroVals h.order

/-- Exact partial zero image: after the cut, a readable byte below `2^55` is `0` inside
`[start, start + n)` and equals its pre-state value outside. -/
theorem zero_prefix_image {readS readT : BitVec 64 → Option (BitVec 8)}
    {start k w n : Nat} {W : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : ZeroPrefixFrame readS readT start k w n W)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : readT q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else readS q = some b := by
  have f := h.frame q hq b hb
  have hst : (BitVec.ofNat 64 start).toNat = start := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  have hlen := h.len
  rw [zeroCut_writes_prefix (M := 8) h,
    lastWrite_zeroLog _ _ _ (by rw [hst]; omega), hst] at f
  by_cases hc : start ≤ q.toNat ∧ q.toNat < start + n
  · simp only [hc] at f ⊢
    exact f
  · simp only [hc] at f ⊢
    exact f

theorem zero_prefix_image_in {readS readT : BitVec 64 → Option (BitVec 8)}
    {start k w n : Nat} {W : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : ZeroPrefixFrame readS readT start k w n W)
    {q : BitVec 64} (hq : q.toNat < 2 ^ 55) {b : BitVec 8} (hb : readT q = some b)
    (hin : start ≤ q.toNat ∧ q.toNat < start + n) : b = 0 := by
  have hi := zero_prefix_image hs fit h q hq b hb
  simpa [hin] using hi

theorem zero_prefix_image_out {readS readT : BitVec 64 → Option (BitVec 8)}
    {start k w n : Nat} {W : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : ZeroPrefixFrame readS readT start k w n W)
    {q : BitVec 64} (hq : q.toNat < 2 ^ 55) {b : BitVec 8} (hb : readT q = some b)
    (hout : ¬ (start ≤ q.toNat ∧ q.toNat < start + n)) : readS q = some b := by
  have hi := zero_prefix_image hs fit h q hq b hb
  simpa [hout] using hi


/-- **D1174 `ZeroRangeAppend` (Row 154)**: compose a full first zero range `[start, start + k1*w1)`
with a contiguous second zero-range prefix `[start + k1*w1, start + k1*w1 + n2)`: proves byte
disjointness, log concatenation (`W1 ++ W2 = byteWrites start 0 (k1*w1 + n2)`), and the resulting
exact prefix image over `[start, start + k1*w1 + n2)`. -/
theorem zero_range_compose_image {readS readT : BitVec 64 → Option (BitVec 8)}
    {start k1 w1 k2 w2 n2 : Nat} {W1 W2 : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k1 * w1 + k2 * w2 ≤ 2 ^ 64)
    (hn2 : n2 ≤ k2 * w2)
    (hz1 : ∀ x ∈ W1, x.2 = 0)
    (ho1 : W1.map (fun x => (true, x.1)) =
      (L3A.flatAccessBytes (L3A.storeRanges start (List.replicate k1 w1))).take (k1 * w1))
    (hz2 : ∀ x ∈ W2, x.2 = 0)
    (ho2 : W2.map (fun x => (true, x.1)) =
      (L3A.flatAccessBytes
        (L3A.storeRanges (start + k1 * w1) (List.replicate k2 w2))).take n2)
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b : BitVec 8, readT q = some b →
      match lastWrite (W1 ++ W2) q with
      | some v => b = v
      | none => readS q = some b) :
    (∀ b ∈ L3A.flatAccessBytes (L3A.storeRanges start (List.replicate k1 w1)),
      b ∉ L3A.flatAccessBytes
        (L3A.storeRanges (start + k1 * w1) (List.replicate k2 w2))) ∧
    W1 ++ W2 = byteWrites (BitVec.ofNat 64 start) (0 : BitVec 8) (k1 * w1 + n2) ∧
    (∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b : BitVec 8, readT q = some b →
      if start ≤ q.toNat ∧ q.toNat < start + (k1 * w1 + n2) then b = 0 else readS q = some b) := by
  have hW1 : W1 = byteWrites (BitVec.ofNat 64 start) (0 : BitVec 8) (k1 * w1) :=
    zeroCut_writesG start (k1 * w1) (List.replicate k1 w1)
      (by rw [sum_replicate]; exact Nat.le_refl _) W1 hz1 ho1
  have hW2 : W2 = byteWrites (BitVec.ofNat 64 (start + k1 * w1)) (0 : BitVec 8) n2 :=
    zeroCut_writesG (start + k1 * w1) n2 (List.replicate k2 w2)
      (by rw [sum_replicate]; exact hn2) W2 hz2 ho2
  have hCat : W1 ++ W2 = byteWrites (BitVec.ofNat 64 start) (0 : BitVec 8) (k1 * w1 + n2) := by
    rw [hW1, hW2, zeroLog_append]
  refine ⟨zeroRange_append_disjoint start k1 w1 k2 w2 fit, hCat, fun q hq b hb => ?_⟩
  have f := hframe q hq b hb
  have hst : (BitVec.ofNat 64 start).toNat = start := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  rw [hCat, lastWrite_zeroLog _ _ _ (by rw [hst]; omega), hst] at f
  by_cases hc : start ≤ q.toNat ∧ q.toNat < start + (k1 * w1 + n2)
  · simp only [hc] at f ⊢; exact f
  · simp only [hc] at f ⊢; exact f

end IsaWitness.Cycle.Proof.L6.L3B
