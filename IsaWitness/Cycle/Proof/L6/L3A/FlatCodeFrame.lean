/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Premises

@[expose] public noncomputable section

/-! # L6 Lane L3A (M5/M8): `FlatCodeFrame` — `flatWordAt` frame on 4 PC bytes -/

open IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

theorem flatWordAt_congr {f g : BitVec 64 → BitVec 8} {v : BitVec 64}
    (h : ∀ i : Fin 4, f (v + BitVec.ofNat 64 i.val) = g (v + BitVec.ofNat 64 i.val)) :
    flatWordAt f v = flatWordAt g v := by
  have h0 : f v = g v := by simpa using h 0
  have h1 : f (v + 1) = g (v + 1) := h 1
  have h2 : f (v + 2) = g (v + 2) := h 2
  have h3 : f (v + 3) = g (v + 3) := h 3
  unfold flatWordAt
  rw [h0, h1, h2, h3]

theorem chipPremises_of_regs_eq {s t : IsaWitness.Std.State}
    (chip : ChipPremises s) (regs : t.regs = s.regs) : ChipPremises t := by
  cases chip
  constructor <;> rw [regs] <;> assumption

end IsaWitness.Cycle.Proof.L6.L3A
