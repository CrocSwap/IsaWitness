/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.FlatLE
set_option autoImplicit false

/-- The little-endian value of `n` bytes of `f` from `va`. -/
def leVal (f : Nat → BitVec 8) (va n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => (f (va + i)).toNat + 256 * acc) 0

end IsaWitness.Std.Leak.FlatLE
