/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Execution invariant `I` strengthened with projected user-register equality to `sX`. -/
def ExecInvP (I : State → Prop) (sX u : State) : Prop :=
  I u ∧ projRegs u = projRegs sX

end IsaWitness.Cycle.Proof.User.Syndrome
