/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Unpack
public import IsaWitness.Std.Forms.ScalarFP.Normalize.Defs
import all IsaWitness.Std.Forms.ScalarFP.Normalize.Defs

@[expose] public section

/-! Fuel and result of the two pure scalar FP mantissa-normalization loops. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

-- CORE: Preserve the Sail loop's fuel boundary for every abstract real carrier.

theorem iterateWhile_model {α β : Type} (condition : α → Bool) (advance : α → α)
    (fuel : Nat) (value : α) :
    ExceptT.run (sailWhileFuelM (m := SailME β) fuel (fun a => pure (condition a)) value
        (fun a => pure (advance a))) =
      (match iterateWhile condition advance fuel value with
       | none => throw (Sail.Error.FuelExhausted "loop")
       | some result => pure (.ok result)) := by
  induction fuel generalizing value with
  | zero => rfl
  | succ fuel ih =>
    change
      (if condition value then
        ExceptT.run (sailWhileFuelM (m := SailME β) fuel (fun a => pure (condition a))
          (advance value) (fun a => pure (advance a)))
      else pure (.ok value)) = _
    rw [iterateWhile]
    cases condition value <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (advance value)

/-- A state on the pure iteration trajectory witnesses completion before the fuel boundary. -/
theorem iterateWhile_terminates {α : Type} (condition : α → Bool) (advance : α → α)
    (fuel index : Nat) (value : α) (within : index < fuel)
    (stop : condition (iterate advance index value) = false) :
    ∃ result, iterateWhile condition advance fuel value = some result ∧ condition result = false := by
  induction index generalizing fuel value with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      change condition value = false at stop
      exact ⟨value, by simp [iterateWhile, stop], stop⟩
  | succ index ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases checked : condition value
      · exact ⟨value, by simp [iterateWhile, checked], checked⟩
      · have nextStop : condition (iterate advance index (advance value)) = false := stop
        obtain ⟨result, ran, done⟩ := ih fuel (advance value) (by omega) nextStop
        exact ⟨result, by simp [iterateWhile, checked, ran], done⟩

variable {real : Type} [SailReal real]

end IsaWitness.Std.Forms.ScalarFP
