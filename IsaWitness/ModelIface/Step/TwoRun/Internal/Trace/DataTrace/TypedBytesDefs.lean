/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
def Bytes (W : Footprint) (sX : State) {α : Type}
    (P : VByte → Prop) (m : SailM α) : Prop :=
  ∀ s v t, ExecInvW W sX s → m s = .ok v t →
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ P b

end IsaWitness.Std.Leak.TypedMem
