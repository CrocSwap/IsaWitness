/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.RegisterProjectionDefs
public import IsaWitness.Cycle.Proof.User.Faults.S3ProjAgree

/-! Register projection at one instruction boundary. -/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem execInvP_start {W : Footprint} {sX : State} (h : ExecInvW W sX sX) :
    ExecInvP W sX sX :=
  ⟨h, fun l _ => UserView.LocAlg.copy_self l sX.regs⟩

theorem projRegs_of_execInvP {W : Footprint} {sX s : State} (h : ExecInvP W sX s) :
    projRegs s = projRegs sX :=
  projRegs_of_agree h.2

end IsaWitness.Cycle.Proof.User.Faults
