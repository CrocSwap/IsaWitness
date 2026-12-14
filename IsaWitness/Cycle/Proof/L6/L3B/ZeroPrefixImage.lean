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

end IsaWitness.Cycle.Proof.L6.L3B
