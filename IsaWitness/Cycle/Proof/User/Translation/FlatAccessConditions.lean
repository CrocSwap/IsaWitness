/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Expand a list of `(isWrite, baseVA, width)` accesses into byte-level `(isWrite, va)` pairs. -/
def flatAccessBytes (L : List (Bool × BitVec 64 × Nat)) : List (Bool × BitVec 64) :=
  L.flatMap fun a => (List.range a.2.2).map fun i => (a.1, a.2.1 + BitVec.ofNat 64 i)

/-- Every store in `L` fits below `2^64` and earlier stores lie below later ones. -/
def IncreasingStores (L : List (Bool × BitVec 64 × Nat)) : Prop :=
  (∀ a ∈ L, a.1 = true → a.2.1.toNat + a.2.2 ≤ 2 ^ 64) ∧
  L.Pairwise fun a b => a.1 = true → b.1 = true → a.2.1.toNat + a.2.2 ≤ b.2.1.toNat

end IsaWitness.Cycle.Proof.User.Translation
