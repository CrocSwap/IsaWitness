/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.L
public import IsaWitness.Chip.Interface.SveV1.S

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

/-- Stage 2 cut on the completed byte addresses. A pending attempt is excluded. -/
structure Cut where
  completed : List (BitVec 64)
  pending : BitVec 64

def Cut.atFault (c : Cut) (p : BytePlan) : Prop :=
  ∃ rest, p.lanes.map p.va = c.completed ++ c.pending :: rest

def Cut.prefixMem {α : Type} (c : Cut) (n : Nat) (old new : BitVec 64 → α)
    (a : BitVec 64) : α :=
  if a ∈ c.completed.take n then new a else old a

def Cut.prefixObs {α : Type} (c : Cut) (n : Nat) (mem : BitVec 64 → α) : List α :=
  (c.completed.take n).map mem

structure CutFacts : Prop where
  pending : ∀ (p : BytePlan) (c : Cut), c.atFault p → (p.lanes.map p.va).Nodup →
    ∀ (α : Type) (old new : BitVec 64 → α) (n : Nat),
      c.prefixMem n old new c.pending = old c.pending
  commute : ∀ (c d : Cut) (n m : Nat),
    (∀ a ∈ c.completed.take n, a ∉ d.completed.take m) →
    ∀ (α : Type) (old x y : BitVec 64 → α),
      c.prefixMem n (d.prefixMem m old y) x = d.prefixMem m (c.prefixMem n old x) y

end IsaWitness.Std.SveV1
