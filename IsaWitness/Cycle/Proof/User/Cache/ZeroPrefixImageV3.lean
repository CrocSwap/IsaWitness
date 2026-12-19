/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroPrefixCut
public import IsaWitness.Cycle.Proof.User.Cache.ZeroPrefixImage
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section

/-! # User Lane L3B (`M7 DcZvaV3`): `ZeroPrefixImageV3` — EL0 visible zero prefix image (D1144) -/

open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Exact EL0 partial zero image over `el0ReadByte?`: inside `[start, start + n)` every readable
byte below `2^55` is `0`; outside it agrees with `el0ReadByte? s`. -/
theorem zero_prefix_imageV3 {s t : State} {start k w n : Nat}
    {W : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : ZeroPrefixCutV3 s t start k w n W)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + n then b = 0 else el0ReadByte? s q = some b :=
  zero_prefix_image hs fit h q hq b hb

/-- Full-block V3 zero image (`n = k * w`). -/
theorem zero_full_imageV3 {s t : State} {start k w : Nat}
    {W : List (BitVec 64 × BitVec 8)}
    (hs : start < 2 ^ 64) (fit : start + k * w ≤ 2 ^ 64)
    (h : ZeroPrefixCutV3 s t start k w (k * w) W)
    (q : BitVec 64) (hq : q.toNat < 2 ^ 55) (b : BitVec 8) (hb : el0ReadByte? t q = some b) :
    if start ≤ q.toNat ∧ q.toNat < start + k * w then b = 0 else el0ReadByte? s q = some b :=
  zero_prefix_image hs fit h q hq b hb

end IsaWitness.Cycle.Proof.User.Cache
