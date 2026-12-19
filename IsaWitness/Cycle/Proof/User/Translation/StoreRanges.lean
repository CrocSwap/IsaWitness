/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Contiguous store accesses with byte widths `ns` starting at `start`. -/
def storeRanges (start : Nat) : List Nat → List (Bool × BitVec 64 × Nat)
  | [] => []
  | n :: ns => (true, BitVec.ofNat 64 start, n) :: storeRanges (start + n) ns

end IsaWitness.Cycle.Proof.User.Translation
