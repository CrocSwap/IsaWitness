/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- A well-formed ZVA block size `n` is a positive divisor of 4096 (`n ≤ 2048`). -/
structure ZvaBlockSize (n : Nat) : Prop where
  pos : 0 < n
  dvdPage : n ∣ 4096
  leHalfPage : n ≤ 2048

end IsaWitness.Cycle.Proof.User.Cache
