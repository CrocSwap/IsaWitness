/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

def BytesV3 (W : Footprint) (sX : State) {α : Type}
    (P : VByte → Prop) (m : SailM α) : Prop :=
  ∀ s v t, ExecInvW W sX s → m s = .ok v t →
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ P b

end IsaWitness.Std.Leak.TypedMem
