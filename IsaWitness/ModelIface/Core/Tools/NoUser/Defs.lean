/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import Lean
public meta import Lean

@[expose] public section

-- CORE: proof-producing search for "this action never ends in an architectural (`.User`)
-- exception". Shape follows IsaWitness.Std.Kit.Tools.NoReturn (join points, constructor cases,
-- model unfolding); the bind rule needs both sides, throws must be non-`.User`, and primitive
-- leaves close by a fixed tactic. Every emitted theorem is checked by the kernel; unknown forms
-- refuse.

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

namespace IsaWitness.Std.Kit.Tools.NoUser
set_option autoImplicit false

/-- Every architectural (`.User`) exception `action` ends in satisfies `P`, from any state. -/
@[expose]
def NoUserBut {σ α : Type} (P : ArmFull.exception → Prop)
    (action : EStateM (Sail.Error ArmFull.exception) σ α) :
    Prop :=
  ∀ before e after, action before = .error (.User e) after → P e

/-- `action` never ends in an architectural (`.User`) exception, from any state. -/
@[expose, reducible] def NoUser {σ α : Type} (action : EStateM (Sail.Error ArmFull.exception) σ α) :
                       Prop :=
  NoUserBut (fun _ => False) action

/-! ## Early-return blocks (`SailME`): no `.User` error, and no `.User` error carried in the
early-return channel -/

abbrev EM (σ : Type) := EStateM (Sail.Error ArmFull.exception) σ
abbrev EE (γ : Type) := Sail.Error ArmFull.exception ⊕ γ

/-- An early-return block never ends in a `.User` error and never returns `.inl (.User _)` (which
`run`
re-raises). -/
@[expose]
def NoUserEBut {σ γ β : Type} (P : ArmFull.exception → Prop) (x : ExceptT (EE γ) (EM σ) β) : Prop :=
  NoUserBut (σ := σ) (α := Except (EE γ) β) P x ∧ ∀ s e t, x s = .ok (.error (.inl (.User e))) t → P
                             e

/-- `NoUserEBut` with no `.User` exception allowed. -/
@[expose, reducible] def NoUserE {σ γ β : Type} (x : ExceptT (EE γ) (EM σ) β) :
                       Prop := NoUserEBut (fun _ => False) x

open Lean Meta Elab Term Command

meta initialize registerTraceClass `isawitness.nouser

/-- Is `action` an early-return block (its type unfolds reducibly to `ExceptT`)? -/
meta def isE (action : Expr) : MetaM Bool := do
  let ty ← whnfR (← inferType action)
  return ty.isAppOf ``ExceptT

meta def judgeType (pred action : Expr) : MetaM Expr := do
  if ← isE action then mkAppM ``NoUserEBut #[pred, action] else mkAppM ``NoUserBut #[pred, action]

meta def checkLaw (pred proof action : Expr) (what : String) : TermElabM Expr := do
  -- The conversion from the law's statement to the requested action is left to the kernel (final
  -- `check`).
  let _ := what
  mkExpectedTypeHint proof (← judgeType pred action)

end IsaWitness.Std.Kit.Tools.NoUser
