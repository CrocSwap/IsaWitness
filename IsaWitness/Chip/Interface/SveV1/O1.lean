/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.F1

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

/-- Stage 2 read observation includes the pending address after the completed reads. -/
def Cut.observe {α : Type} (read : Cut) (mem : BitVec 64 → α) : List α :=
  (read.completed ++ [read.pending]).map mem

structure ScheduleFacts : Prop where
  shrink : ∀ {α : Type} (read write : Cut) (old new : BitVec 64 → α) {m n : Nat},
    m ≤ n → read.observe (write.prefixMem n old new) = read.observe old →
      read.observe (write.prefixMem m old new) = read.observe old
  silent : ∀ {α : Type} (read : Cut) (peer : (BitVec 64 → α) → BitVec 64 → α),
    (∀ mem a, a ∈ read.completed ∨ a = read.pending → peer mem a = mem a) →
    ∀ left right, read.observe (peer left) = read.observe (peer right) ↔
      read.observe left = read.observe right

end IsaWitness.Std.SveV1
