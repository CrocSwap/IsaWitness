/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak

namespace IsaWitness.Std.Leak

/-- Public register agreement for the policy where the EL0 stack pointer is public.
The original relation still permits differences in SP_EL0. -/
@[expose] public def UserContentRegsEqV2 (a b : ArmFull.Regs) : Prop :=
  UserContentRegsEq a b ∧ a.SP_EL0 = b.SP_EL0

end IsaWitness.Std.Leak
