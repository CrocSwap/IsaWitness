/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode.MrsDispatch
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Evaluate the first true guard, in the order used by the Sail dispatcher. -/
def selectFirst {α β : Type} : List (Bool × α) → (α → β) → β → β
  | [], _, other => other
  | (accept, value) :: tail, choose, other =>
    if accept then choose value else selectFirst tail choose other

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem selectFirst_append {α β : Type} (xs ys : List (Bool × α)) (f : α → β) (other : β) :
    selectFirst (xs ++ ys) f other = selectFirst xs f (selectFirst ys f other) := by
  induction xs with
  | nil => rfl
  | cons pair tail ih => obtain ⟨b,x⟩ := pair; cases b <;> first | exact ih | rfl

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem selectFirst_option {α β : Type} (xs : List (Bool × α)) (f : α → β) (other : β) :
    selectFirst xs f other = (selectFirst xs some none).elim other f := by
  induction xs with
  | nil => rfl
  | cons pair tail ih => obtain ⟨b,x⟩ := pair; cases b <;> first | exact ih | rfl

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem discard (m : SailM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s
  cases h : m s with
  | ok v t => cases v; simp [Bind.bind, EStateM.bind, h, pure, EStateM.pure]
  | error e t => simp [Bind.bind, EStateM.bind, h]

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem selectFirst_resume {α : Type} (xs : List (Bool × α)) (run : α → SailM Unit)
    (rest : SailM Unit) :
    (do let next ← selectFirst xs (fun h => run h >>= fun _ => pure false) (pure true)
        if next then rest else pure ()) = selectFirst xs run rest := by
  induction xs with
  | nil => simp [selectFirst]
  | cons pair tail ih =>
    obtain ⟨b,x⟩ := pair
    cases b
    · exact ih
    · simp only [selectFirst, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, discard]


end IsaWitness.Std.UserView.Decode.MrsDispatch
end
