module
public import IsaWitness.Std.Kit.Translate.Internal.Spec
public import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Arch.Translate.Internal.Props
public import IsaWitness.Std.Kit.Translate.Internal.View

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Wf` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Wf`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- Every value a computation returns satisfies `P`. -/
def OkAll {α : Type} (m : SailM α) (P : α → Prop) : Prop := ∀ s v s', m s = .ok v s' → P v

end IsaWitness.Std.Translate.Proof
