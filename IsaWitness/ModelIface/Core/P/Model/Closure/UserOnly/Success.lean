/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Contracts

import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Contracts

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull

namespace IsaWitness.Std.Kit.Closure.UserOnly
set_option autoImplicit false

/-- A User-only action with no architectural error at this state succeeds. -/
theorem ok_of_userOnly_of_noUser {α : Type} {action : SailM α} {s : St}
    (safe : UserOnly action) (noUser : ∀ e t, action s ≠ .error (.User e) t) :
    ∃ value t, action s = .ok value t := by
  have allowed := runs_iff.1 ((userOnly_iff action).1 safe) s trivial
  cases outcome : action s with
  | ok value t => exact ⟨value, t, rfl⟩
  | error e t =>
    rw [outcome] at allowed
    cases e with
    | User reason => exact False.elim (noUser reason t outcome)
    | _ => exact False.elim allowed

end IsaWitness.Std.Kit.Closure.UserOnly
end
