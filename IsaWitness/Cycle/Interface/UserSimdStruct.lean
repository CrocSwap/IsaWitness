/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserEntry
public import IsaWitness.Cycle.Interface.UserRoutes

/-! SIMD structure instruction outcome. -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
set_option autoImplicit false

/-- D393 `LaneTripleCycle` target shape: an indexed LD3 cycle with EC=24 fault leaves
the two prior destination vector lanes overwritten while preserving the remaining state. -/
def LaneTripleOutcome (_s t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 36

end IsaWitness.Std.Cycle.Proof
