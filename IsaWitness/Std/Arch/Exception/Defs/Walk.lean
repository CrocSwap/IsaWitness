module
public import IsaWitness.Std.Arch.Exception.Defs.Svc

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Walk` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Walk`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- A query at every state of the root's class. -/
def RQ {α : Type} (r : State) (x : SailM α) (v : α) : Prop := ∀ t, Same r t → Keeps x t v

end IsaWitness.Std.Exception
