/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Rel

/-!
# Algebraic Lemmas for Core Relation Operators

Separated from `IsaWitness.Std.MemModel.Rel` so `Rel`, `Variant`, `Exec`, and
`Cat.*` remain pure definitions (C7-clean foundational spec modules).
-/
namespace IsaWitness.Std.MemModel

set_option autoImplicit false
@[expose] public section

theorem TransGen.trans {α : Type} {r : Rel α} {a b c : α}
    (hab : TransGen r a b) (hbc : TransGen r b c) : TransGen r a c := by
  induction hbc with
  | single h => exact TransGen.tail hab h
  | tail _ h ih => exact TransGen.tail (ih hab) h

theorem TransGen.head {α : Type} {r : Rel α} {a b c : α}
    (hab : r a b) (hbc : TransGen r b c) : TransGen r a c :=
  TransGen.trans (TransGen.single hab) hbc

theorem TransGen.mono {α : Type} {r s : Rel α} (h : ∀ x y, r x y → s x y)
    {a b : α} (hab : TransGen r a b) : TransGen s a b := by
  induction hab with
  | single hxy => exact TransGen.single (h _ _ hxy)
  | tail _ hbc ih => exact TransGen.tail ih (h _ _ hbc)

theorem ReflTransGen.trans {α : Type} {r : Rel α} {a b c : α}
    (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ h ih => exact ReflTransGen.tail (ih hab) h

theorem rComp_mono {α : Type} {r₁ r₂ s₁ s₂ : Rel α}
    (hr : Included r₁ r₂) (hs : Included s₁ s₂) :
    Included (rComp r₁ s₁) (rComp r₂ s₂) := by
  intro x z ⟨y, hxy, hyz⟩
  exact ⟨y, hr x y hxy, hs y z hyz⟩

theorem rUnion_mono {α : Type} {r₁ r₂ s₁ s₂ : Rel α}
    (hr : Included r₁ r₂) (hs : Included s₁ s₂) :
    Included (rUnion r₁ s₁) (rUnion r₂ s₂) := by
  intro x y h
  cases h with
  | inl h1 => exact Or.inl (hr x y h1)
  | inr h2 => exact Or.inr (hs x y h2)

theorem rPlus_idemp {α : Type} {r : Rel α} :
    Included (rComp (rPlus r) (rPlus r)) (rPlus r) := by
  intro x z ⟨y, hxy, hyz⟩
  exact TransGen.trans hxy hyz

theorem irrefl_of_included {α : Type} {r s : Rel α}
    (h : Included r s) (hs : Irreflexive s) : Irreflexive r :=
  fun x hrx => hs x (h x x hrx)

theorem acyclic_of_included {α : Type} {r s : Rel α}
    (h : Included r s) (hs : Acyclic s) : Acyclic r :=
  fun x hrx => hs x (TransGen.mono h hrx)

theorem empty_of_included {α : Type} {r s : Rel α}
    (h : Included r s) (hs : EmptyRel s) : EmptyRel r :=
  fun x y hxy => hs x y (h x y hxy)

end
end IsaWitness.Std.MemModel
