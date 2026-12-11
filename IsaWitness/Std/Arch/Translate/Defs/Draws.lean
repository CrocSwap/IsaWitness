module
public import IsaWitness.Std.Arch.Translate.Internal.Bytes

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Draws` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Draws`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- A computation that always succeeds and leaves the state unchanged (an oracle draw at a fixed label). -/
def Quiet {α : Type} (m : SailM α) : Prop := ∀ t : State, ∃ v, m t = .ok v t

/-- Rewrite form: the value is whatever the oracle gives; the state is unchanged. -/
noncomputable def Quiet.val {α : Type} {m : SailM α} (h : Quiet m) (t : State) : α := Classical.choose (h t)

end IsaWitness.Std.Translate.Proof
