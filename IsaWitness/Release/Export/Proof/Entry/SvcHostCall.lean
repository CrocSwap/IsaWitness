/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Proof
namespace IsaWitness.Release.Export.Proof.Entry
set_option autoImplicit false

/-- SVC setup writes SEE and uses the three SVC call footprints. None changes HCR_EL2. -/
theorem svcHost_call {sX u : State} (host : SvcHost sX)
    (inv : ExecInvW (execWritesFp ([Loc.bInt .SEE] ++ callWrites
      [.checkSupervisorTrap, .callSupervisor, .branchTargetException])) sX u) : SvcHost u :=
  svcHost_of_execInvW host (by decide +kernel) inv

end IsaWitness.Release.Export.Proof.Entry
