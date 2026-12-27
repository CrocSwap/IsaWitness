/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Proof
namespace IsaWitness.Release.Export.Proof.Entry
set_option autoImplicit false

/-- `SvcHost` is preserved across any `ExecInvW W sX u` whose footprint excludes `HCR_EL2`. -/
theorem svcHost_of_execInvW {W : Footprint} {sX u : State}
    (host : SvcHost sX)
    (hdisj : ∀ l ∈ W, LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false)
    (inv : ExecInvW W sX u) : SvcHost u := by
  have hcomm := LocAlg.copy_restore_comm hdisj u.regs sX.regs u.regs
  rw [inv.2, LocAlg.copy_self] at hcomm
  have heq := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2) (hcomm.trans inv.2)
  simp only [Loc.copy] at heq
  exact svcHost_of_hcr host heq

end IsaWitness.Release.Export.Proof.Entry
