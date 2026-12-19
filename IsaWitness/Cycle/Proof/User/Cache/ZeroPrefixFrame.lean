/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.Cycle.Proof.User.Translation.StoreRanges
public import IsaWitness.Cycle.Proof.User.Translation.FlatAccessConditions

@[expose] public noncomputable section
open IsaWitness.Std.ByteLog
namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Abstract prefix-cut frame relating pre-state `readS` and post-state `readT` via a committed
byte-write log `W` of length `n` over a uniform zero range `(start, k, w)`. -/
structure ZeroPrefixFrame (readS readT : BitVec 64 → Option (BitVec 8))
    (start k w n : Nat) (W : List (BitVec 64 × BitVec 8)) : Prop where
  len : n ≤ k * w
  order : W.map (fun x => (true, x.1)) =
    (Translation.flatAccessBytes (Translation.storeRanges start (List.replicate k w))).take n
  zeroVals : ∀ x ∈ W, x.2 = 0
  frame : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b : BitVec 8, readT q = some b →
    match lastWrite W q with
    | some v => b = v
    | none => readS q = some b

end IsaWitness.Cycle.Proof.User.Cache
