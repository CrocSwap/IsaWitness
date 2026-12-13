/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.S1

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- A compiled closure contract proves the L1 run-level obligation at an admissible entry. -/
theorem noME_of_userRuns {α : Type} {start : State → Prop} {normal : α → State → Prop}
    {exceptional : exception → State → Prop} {action : SailM α} {state : State}
    (checked : Runs start normal exceptional action) (ready : start state) :
    NoME action state := by
  apply noME_iff.2
  intro error after outcome
  have result := runs_iff.1 checked state ready
  rw [outcome] at result
  cases error with
  | User e => exact ⟨e, rfl⟩
  | _ => exact False.elim result

theorem noME_of_userOnly {α : Type} {action : SailM α} {state : State}
    (checked : UserOnly action) : NoME action state :=
  noME_of_userRuns (userOnly_iff _ |>.1 checked) trivial

end IsaWitness.Std.UserView
end
