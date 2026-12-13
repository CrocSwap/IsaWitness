/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Tail

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Forward reasoning over an observed run: how an outcome of `x >>= f` splits into the outcomes of
  `x` and `f`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- An error of a bind comes either from the first action or from the continuation after a
  successful first action. -/
theorem bind_error {α β : Type} {x : SailM α} {f : α → SailM β} {s t : State} {e : Sail.Error
    exception}
    (h : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ v u, x s = .ok v u ∧ f v u = .error e t := by
  simp only [bind, EStateM.bind] at h
  rcases hx : x s with ⟨v, u⟩ | ⟨e', u⟩ <;> rw [hx] at h
  · exact Or.inr ⟨v, u, rfl, h⟩
  · cases h; exact Or.inl rfl

/-- A first action that never throws an architectural exception and does not fail otherwise passes
  the outcome on. -/
theorem bind_error_of_ok {α β : Type} {x : SailM α} {f : α → SailM β} {s t : State} {e : Sail.Error
    exception}
    (h : (x >>= f) s = .error e t) (hx : ∀ e' u, x s ≠ .error e' u) :
    ∃ v u, x s = .ok v u ∧ f v u = .error e t := by
  rcases bind_error h with h1 | h1
  · exact absurd h1 (hx _ _)
  · exact h1

end IsaWitness.Std.Exception
