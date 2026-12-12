module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

/-- An event summary at a fixed instruction entry. Each successful return
preserves the execution invariant for the next part of the same call. -/
@[expose] public def BytesV3 (W : Footprint) (sX : State) {α : Type}
    (P : VByte → Prop) (m : SailM α) : Prop :=
  ∀ s v t, ExecInvW W sX s → m s = .ok v t →
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ P b

end IsaWitness.Std.Leak.TypedMem
