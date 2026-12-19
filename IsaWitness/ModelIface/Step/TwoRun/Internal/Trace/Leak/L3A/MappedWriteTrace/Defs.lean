/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.WalkEventV3

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak
set_option autoImplicit false

/-- Decomposition at the final aligned RAM write, before filtering any events. -/
def MappedWriteSteps : Prop :=
  ∀ t, (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t →
    ∃ (u : State) (ad : AddressDescriptor) (ret : PhysMemRetStatus),
      IsaWitness.Std.Leak.EventsPrefix start u ∧ (∀ e ∈ eventDelta start u, WalkEventV3 e) ∧
      ad.vaddress = 0#64 ∧ ad.paddress.address = 0x20000 ∧
      PhysMemWrite ad 8 storeAcc none 0 u = .ok ret t

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
