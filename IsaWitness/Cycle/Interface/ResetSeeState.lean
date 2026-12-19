/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SeeReset

@[expose] public noncomputable section
namespace IsaWitness.Cycle.Proof.User.Entry
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Reset value of the Sail decoder latch. -/
def seeResetValue : Int := -1

/-- Cycle entry uses the architectural SEE reset. -/
abbrev resetSeeState (s : State) : State := seeReset s

end IsaWitness.Cycle.Proof.User.Entry
