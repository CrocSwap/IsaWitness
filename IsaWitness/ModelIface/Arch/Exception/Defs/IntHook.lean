module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.IntEntries

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.IntHook` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.IntHook`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000



omit hMF in
/-- **Pending interrupt hook (statement).** On AArch64 and without TME, with the pending-interrupt
queries running without effects, `TakePendingInterrupts` either takes no interrupt (`false`,
registers, memory and
events unchanged) or runs exactly one of the six modeled entries and returns `true`. -/
def InterruptHook : Prop :=
  ∀ (req : InterruptReq) (s : State),
    (∀ t, Same s t → Keeps (UsingAArch32 ()) t false) → (∀ t, Same s t → Keeps (HaveTME ()) t false)
        →
    (∀ t m, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts m) t v) →
    (∀ t m, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts m) t v) →
    ∃ (Y : SailM Bool) (s' : State), Same s s' ∧ TakePendingInterrupts req s = Y s' ∧
      (Y = pure false ∨ ∃ E ∈ interruptEntries req.iesb_req, Y = (do E; pure true))

end IsaWitness.Std.Exception
