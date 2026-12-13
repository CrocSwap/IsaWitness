module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Choice.Internal.DeadDraw
public import IsaWitness.ModelIface.Arch.Translate.Defs.Det

/-! Definitions of `IsaWitness.Std.Arch.Choice.Internal.DeadDrawDet` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Choice.Internal.DeadDrawDet`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof (DetH Frame)
namespace IsaWitness.Std
set_option autoImplicit false

/-- `DeadDraw` restricted to start states satisfying `P`. -/
def DeadDrawOn {α β : Type} (P : State → Prop) (m : SailM α) (out : α → State → β) : Prop :=
  ∀ s s' : State, P s → OracleVariant s s' →
    (∃ v u v' u', m s = .ok v u ∧ m s' = .ok v' u' ∧ out v u = out v' u') ∨
    (∃ e u e' u', m s = .error e u ∧ m s' = .error e' u')

end IsaWitness.Std
