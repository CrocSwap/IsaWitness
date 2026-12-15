/- SPDX-License-Identifier: Apache-2.0 -/
module
/-!
# Relation and Event-Set Algebra for Axiomatic Memory Models (M1)

Pure Lean 4 core (no Mathlib) relation algebra mirroring the `.cat` language
operators used by Arm `aarch64.cat` (herdtools7 7.59, commit `6a13e0317d`).
-/
namespace IsaWitness.Std.MemModel

set_option autoImplicit false
@[expose] public section

/-- Predicate representing a set of events. -/
abbrev ESet (α : Type) := α → Prop

/-- Binary relation over events. -/
abbrev Rel (α : Type) := α → α → Prop

/-! ## Event-set operations -/

def sEmpty {α : Type} : ESet α := fun _ => False
def sUniv {α : Type} : ESet α := fun _ => True
def sInter {α : Type} (A B : ESet α) : ESet α := fun x => A x ∧ B x
def sUnion {α : Type} (A B : ESet α) : ESet α := fun x => A x ∨ B x
def sDiff {α : Type} (A B : ESet α) : ESet α := fun x => A x ∧ ¬ B x
def sCompl {α : Type} (A : ESet α) : ESet α := fun x => ¬ A x

/-! ## Transitive and reflexive-transitive closures (core inductive) -/

/-- Non-empty transitive closure `r+` (core `TransGen`, no Mathlib). -/
inductive TransGen {α : Type} (r : Rel α) : Rel α where
  | single {a b : α} : r a b → TransGen r a b
  | tail {a b c : α} : TransGen r a b → r b c → TransGen r a c

/-- Reflexive-transitive closure `r*`. -/
inductive ReflTransGen {α : Type} (r : Rel α) : Rel α where
  | refl {a : α} : ReflTransGen r a a
  | tail {a b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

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

/-! ## Relation operations (mirroring `.cat` syntax) -/

/-- Empty relation (`0`). -/
def rEmpty {α : Type} : Rel α := fun _ _ => False

/-- Identity relation (`id`). -/
def rId {α : Type} : Rel α := fun x y => x = y

/-- Identity relation restricted to set `S` (`[S]`). -/
def rIdOn {α : Type} (S : ESet α) : Rel α := fun x y => x = y ∧ S x

/-- Relation union (`r | s`). -/
def rUnion {α : Type} (r s : Rel α) : Rel α := fun x y => r x y ∨ s x y

/-- Relation intersection (`r & s`). -/
def rInter {α : Type} (r s : Rel α) : Rel α := fun x y => r x y ∧ s x y

/-- Relation difference (`r \ s`). -/
def rDiff {α : Type} (r s : Rel α) : Rel α := fun x y => r x y ∧ ¬ s x y

/-- Relation complement (`~r`). -/
def rCompl {α : Type} (r : Rel α) : Rel α := fun x y => ¬ r x y

/-- Relational composition (`r ; s`). -/
def rComp {α : Type} (r s : Rel α) : Rel α := fun x z => ∃ y, r x y ∧ s y z

/-- Relational inverse (`r^-1`). -/
def rInv {α : Type} (r : Rel α) : Rel α := fun x y => r y x

/-- Cartesian product (`A * B`). -/
def rCart {α : Type} (A B : ESet α) : Rel α := fun x y => A x ∧ B y

/-- Reflexive closure (`r?` = `r | id`). -/
def rOpt {α : Type} (r : Rel α) : Rel α := rUnion r rId

/-- Transitive closure (`r+`). -/
def rPlus {α : Type} (r : Rel α) : Rel α := TransGen r

/-- Reflexive-transitive closure (`r*`). -/
def rStar {α : Type} (r : Rel α) : Rel α := ReflTransGen r

/-- Domain of a relation (`domain(r)`). -/
def rDom {α : Type} (r : Rel α) : ESet α := fun x => ∃ y, r x y

/-- Range of a relation (`range(r)`). -/
def rRan {α : Type} (r : Rel α) : ESet α := fun y => ∃ x, r x y

/-- Intervening effect helper (`intervening(S, r) = r ; [S] ; r`, `aarch64util.cat:135`). -/
def intervening {α : Type} (S : ESet α) (r : Rel α) : Rel α :=
  rComp (rComp r (rIdOn S)) r

/-! ## Relation properties & axioms -/

def EmptyRel {α : Type} (r : Rel α) : Prop := ∀ x y, ¬ r x y
def Irreflexive {α : Type} (r : Rel α) : Prop := ∀ x, ¬ r x x
def Acyclic {α : Type} (r : Rel α) : Prop := Irreflexive (rPlus r)
def Included {α : Type} (r s : Rel α) : Prop := ∀ x y, r x y → s x y
def Transitive {α : Type} (r : Rel α) : Prop := ∀ x y z, r x y → r y z → r x z
def TotalOn {α : Type} (S : ESet α) (r : Rel α) : Prop :=
  ∀ x y, S x → S y → x ≠ y → r x y ∨ r y x

/-- Strict total order on a subset `S`. -/
structure StrictTotalOrderOn {α : Type} (S : ESet α) (r : Rel α) : Prop where
  sub_dom : ∀ x y, r x y → S x ∧ S y
  irrefl : Irreflexive r
  trans : Transitive r
  total : TotalOn S r

/-! ## Basic algebraic lemmas -/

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
