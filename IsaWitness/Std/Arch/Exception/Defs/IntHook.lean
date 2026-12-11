module
public import IsaWitness.Std.Arch.Exception.Defs.IntEntries

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.IntHook` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.IntHook`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- From any state register-equal to `s0`, `X` behaves as some `Y` with `P Y` run at a state register-equal to
`s0`. -/
def LeadFrom {α : Type} (s0 : State) (X : SailM α) (t : State) (P : SailM α → Prop) : Prop :=
  Same s0 t → ∃ (Y : SailM α) (s' : State), P Y ∧ Same s0 s' ∧ X t = Y s'

/-- The six modeled AArch64 interrupt entries. -/
def interruptEntries (esb : Bool) : List (SailM Unit) :=
  [AArch64_TakeVirtualFIQException (), AArch64_TakeVirtualIRQException (), AArch64_TakeVirtualSErrorException (),
   AArch64_TakePhysicalFIQException (), AArch64_TakePhysicalIRQException (), AArch64_TakePhysicalSErrorException esb]

/-- **Pending interrupt hook (statement).** On AArch64 and without TME, with the pending-interrupt
queries running without effects, `TakePendingInterrupts` either takes no interrupt (`false`, registers, memory and
events unchanged) or runs exactly one of the six modeled entries and returns `true`. -/
def InterruptHook : Prop :=
  ∀ (req : InterruptReq) (s : State),
    (∀ t, Same s t → Keeps (UsingAArch32 ()) t false) → (∀ t, Same s t → Keeps (HaveTME ()) t false) →
    (∀ t m, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts m) t v) →
    (∀ t m, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts m) t v) →
    ∃ (Y : SailM Bool) (s' : State), Same s s' ∧ TakePendingInterrupts req s = Y s' ∧
      (Y = pure false ∨ ∃ E ∈ interruptEntries req.iesb_req, Y = (do E; pure true))

end IsaWitness.Std.Exception
