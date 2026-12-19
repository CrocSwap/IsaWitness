/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ProjectionLocations

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- The strong invariant: `ExecInvW` plus agreement with start on `errorOrderUserLocs`. -/
def ExecInvP (W : Footprint) (sX s : State) : Prop :=
  ExecInvW W sX s ∧ Agree errorOrderUserLocs sX.regs s.regs

end IsaWitness.Cycle.Proof.User.Faults
