/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.Initial

/-! The post-free path restores the caller's frame and returns the comparison as a boolean. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.Export
namespace IsaWitness.Release.Function.IsCanonical.Tail
set_option autoImplicit false

theorem restored (e : Ent) (i : Nat) (lo : 19 ≤ i) (hi : i ≤ 30)
    (hkeep : 24 ≤ i → i ≤ 28 → e.g0[i] = e.saved[i]) :
    (e.gAt 8)[i] = e.saved[i] := by
  have h' : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨
      i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Ent.gAt, Ent.stepG] <;> exact hkeep (by decide) (by decide)

theorem output (e : Ent) {s t : State} (h : Inv e s 8 t)
    (hkeep : ∀ i : Nat, 24 ≤ i → ∀ _hi : i ≤ 28, e.g0[i] = e.saved[i]) :
    t.regs.gpr[0] = e.result ∧ t.regs.SP_EL0 = e.sp + 64#64 ∧
    (∀ i : Nat, 19 ≤ i → ∀ _hi : i ≤ 30, t.regs.gpr[i] = e.saved[i]) ∧
    (∀ x, KitMem.Untagged x → el0ReadByte? (seeReset t) x = e.V x) := by
  rw [h.gpr]
  refine ⟨?_, h.sp, fun i lo hi => restored e i lo hi (hkeep i), h.view⟩
  simp [Ent.gAt, Ent.stepG]

end IsaWitness.Release.Function.IsCanonical.Tail
