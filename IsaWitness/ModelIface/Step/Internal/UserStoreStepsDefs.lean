/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.WalkEventV3

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak
namespace IsaWitness.ModelIface.Step.Export.UserStoreSteps
set_option autoImplicit false

def Cut (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (v : BitVec (8 * n)) (pa : Nat) (t : State) : Prop :=
  ∃ (u : State) (ad : AddressDescriptor) (ret : PhysMemRetStatus),
    EventsPrefix s u ∧ (∀ e ∈ eventDelta s u, WalkEventV3 e) ∧
    ad.vaddress = va ∧ ad.paddress.address.toNat = pa ∧
    PhysMemWrite ad n acc none v u = .ok ret t

end IsaWitness.ModelIface.Step.Export.UserStoreSteps
