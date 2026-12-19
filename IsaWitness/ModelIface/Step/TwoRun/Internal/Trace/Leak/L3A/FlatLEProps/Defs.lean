/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false

/-- Write `n` little-endian bytes of `v` into total flat memory `f` starting at `va`. -/
def leStore (f : Nat → BitVec 8) (va n v : Nat) (a : Nat) : BitVec 8 :=
  if va ≤ a ∧ a < va + n then BitVec.ofNat 8 (v / 256 ^ (a - va) % 256) else f a

end IsaWitness.ModelIface.Step.Leak.L3A
