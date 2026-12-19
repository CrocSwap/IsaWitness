/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- The SEE-reset state: the decode latch cleared before a cycle. -/
def seeReset (s : State) : State := { s with regs := Register.SEE.set (-1) s.regs }

end IsaWitness.Std.Cycle
