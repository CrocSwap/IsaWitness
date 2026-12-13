/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Closure.UserOnly.Primitives

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly
set_option autoImplicit false

private def safeEarlyResult {ε α : Type} : Except (Sail.Error exception ⊕ ε) α → St → Prop
  | .error (.inl (.User _)), _ => True
  | .error (.inl _), _ => False
  | _, _ => True

/-- A Sail early-return block may carry an error in `ExceptT`'s value. A lifted model error is
excluded before the block is lowered, as well as a direct model error from its state monad. -/
def SafeME {ε α : Type} (action : SailME ε α) : Prop :=
  Runs (fun _ => True) safeEarlyResult (fun _ _ => True) (ExceptT.run action)

namespace Auto
end Auto

open Lean Elab Tactic

end IsaWitness.Std.Kit.Closure.UserOnly
end
