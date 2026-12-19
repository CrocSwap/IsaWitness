/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Release
namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Exception Class (EC, bits [31:26]) of `Boundary.entryEsr t`. -/
def esrClass (t : State) : Nat := ((Boundary.entryEsr t).toNat >>> 26) % 64

end IsaWitness.Cycle.Proof.User.Syndrome
