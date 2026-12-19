/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- The allowed `User` exception kinds of a case program. -/
def AllowedExc (e : exception) : Prop :=
  (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true

/-- An allowed result: `I` after a normal end; after an allowed `User` exception, `E` if it is
`ExceptionTaken`,
else `I`; never a model error. -/
def RunOK {α : Type} (I E : State → Prop) : EStateM.Result (Sail.Error exception) State α → Prop
  | .ok _ t => I t
  | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else I t)
  | .error _ _ => False

/-- `RunOK` with the strong invariant `Is` on normal results and the weak `Iw` on untaken error
  results. -/
def RunOK2 {α : Type} (Is Iw E : State → Prop) : EStateM.Result (Sail.Error exception)
    State α → Prop
  | .ok _ t => Is t
  | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False

end IsaWitness.Std.Cycle.Proof
