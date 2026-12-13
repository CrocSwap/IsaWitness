module
public import IsaWitness.ModelIface.Core.Interface.Summary
public import ArmFull
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.Agreement ([F], land-2 rows)

The sequential-agreement vocabulary of v10 `UserView` (`ProjStep.Defs.ResRel`,
`Agreement.Internal.SequentialAgreement.{ActionAgreement, ActionRequires}`) under its v10 names, and
`ActionRequiresClosed` (D652), so that
Summary's relational rows, Step and Cycle state the same claim. `ActionRequires` is over Core's
`SameNonRegs`. Definitions only (C7); their theorems stay with their provers (Step).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.Std.UserView

/-- Related results: equal values (or equal errors), registers agreeing on `V`, non-register state
`M`-related. -/
def ResRel {α : Type} (V : List Loc) (M : State → State → Prop) :
    EStateM.Result (Sail.Error exception) State α → EStateM.Result (Sail.Error exception) State α →
      Prop
  | .ok v t, .ok v' t' => v = v' ∧ Agree V t.regs t'.regs ∧ M t t'
  | .error e t, .error e' t' => e = e' ∧ Agree V t.regs t'.regs ∧ M t t'
  | _, _ => False

def ActionAgreement {α : Type} (V : List Loc) (M : State → State → Prop) (action : SailM α) :
    Prop :=
  ∀ s t, Agree V s.regs t.regs → M s t → ResRel V M (action s) (action t)

@[irreducible] def ActionRequires {α : Type} (reads : List Loc) (p : SailM α) : Prop :=
  ∀ V, (∀ l ∈ reads, l ∈ V) → ActionAgreement V IsaWitness.ModelIface.SameNonRegs p

/-- D652: the claim restricted to bit-closed views (every `Loc` sharing a bit with a member is
listed). It follows from a function's `RespectsRel` summary when the summary's reads lie in `reads`;
the unrestricted `ActionRequires` does not (field copies inside an unread register). -/
@[irreducible] def ActionRequiresClosed {α : Type} (reads : List Loc) (p : SailM α) : Prop :=
  ∀ V, (∀ l ∈ reads, l ∈ V) → IsaWitness.ModelIface.BitClosed V →
    ActionAgreement V IsaWitness.ModelIface.SameNonRegs p

end IsaWitness.Std.UserView
