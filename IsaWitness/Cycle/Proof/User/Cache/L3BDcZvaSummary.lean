/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroVisibleBridge
public import IsaWitness.Cycle.Proof.User.Cache.DcZeroScopeKit
public import IsaWitness.Cycle.Proof.User.Cache.DcZvaFrameKit

@[expose] public noncomputable section

/-! # User Lane L3B (`M7 DcZvaV3`): `L3BDcZvaSummary` — unified Cycle DcZvaV3 summary (D1144) -/

open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Combined prefix-cut + block-alignment summary: every byte inside `[start, start + n)` reads
`0` and every byte outside preserves `el0ReadByte? s`, with all byte addresses distinct. -/
theorem l3b_zeroPrefix_and_nodup {s t : State} {start k w n : Nat}
    {W : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : ZeroPrefixCutV3 s t start k w n W) :
    ((List.range n).map (fun i => BitVec.ofNat 64 start + BitVec.ofNat 64 i)).Nodup ∧
    (∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b : BitVec 8, el0ReadByte? t q = some b →
      if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else el0ReadByte? s q = some b) :=
  ⟨zvaBlock_nodup (by have := h.len; omega),
    fun q hq b hb => zero_prefix_imageV3 hs fit h q hq b hb⟩

end IsaWitness.Cycle.Proof.User.Cache
