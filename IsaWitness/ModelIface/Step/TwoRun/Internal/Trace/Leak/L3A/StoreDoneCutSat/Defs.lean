/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes
public import IsaWitness.Base.Interface.MemCall

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak
set_option autoImplicit false

/-- The typed VA trace obligation for this concrete successful call. -/
def MappedWriteBytes : Prop :=
  ∀ t, (Mem.Call.writePO 0#64 8 storeAcc false false 0).run start = .ok () t →
    ∀ b, b ∈ runBytes start t ↔ b ∈ accBytes [(true, 0#64, 8)]

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
