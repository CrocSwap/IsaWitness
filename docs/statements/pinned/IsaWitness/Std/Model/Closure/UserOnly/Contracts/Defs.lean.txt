/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Closure.Core

public section

/-! Contracts for Sail actions whose only errors are architectural exceptions. The normal and
exceptional predicates retain the state facts needed by subsequent model guards. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly

set_option autoImplicit false

/-- A result either satisfies the normal postcondition or raises an allowed architectural exception. -/
@[expose] def Allowed {α : Type} (normal : α → St → Prop) (exceptional : exception → St → Prop) :
    EStateM.Result (Sail.Error exception) St α → Prop
  | .ok value state => normal value state
  | .error (.User reason) state => exceptional reason state
  | .error _ _ => False

/-- A checked contract for a Sail action at the states satisfying its entry predicate. -/
def Runs {α : Type} (start : St → Prop) (normal : α → St → Prop)
    (exceptional : exception → St → Prop) (action : SailM α) : Prop :=
  ∀ state, start state → Allowed normal exceptional (action state)

/-- The action can only finish normally or raise a modelled architectural exception. -/
@[irreducible] def UserOnly {α : Type} (action : SailM α) : Prop :=
  Runs (fun _ => True) (fun _ _ => True) (fun _ _ => True) action

end IsaWitness.Std.Kit.Closure.UserOnly
end
