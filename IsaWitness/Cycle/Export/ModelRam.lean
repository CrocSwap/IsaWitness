/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ModelRam
public import IsaWitness.Cycle.Interface.Vocab

/-! The caller proves that translation reads and successful page mappings lie in its RAM domain.
These rules supply the byte backing and the page bound. -/
public section
namespace IsaWitness.Cycle.Export.ModelRam
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

theorem byte {s : State} {ram : Nat → Prop} (h : IsaWitness.Std.Cycle.ModelRam s ram) {a : Nat}
    (ha : ram a) : BackedRam s a := by
  refine ⟨?_, h.ordinary a ha⟩
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.isSome_getElem?_iff_mem]
  exact h.present a ha

theorem descriptor {s : State} {ram : Nat → Prop} (h : IsaWitness.Std.Cycle.ModelRam s ram)
    {d : Nat}
    (mapped : ∀ i < 8, ram (d + i)) : ∀ i < 8, BackedRam s (d + i) :=
  fun i hi => byte h (mapped i hi)

theorem page {s : State} {ram : Nat → Prop} (h : IsaWitness.Std.Cycle.ModelRam s ram) {pa : Nat}
    (mapped : ∀ i < 4096, ram (pageBase pa + i)) :
    pageBase pa + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam s (pageBase pa + i) :=
  ⟨h.below _ (mapped 4095 (by decide)), fun i hi => byte h (mapped i hi)⟩

end IsaWitness.Cycle.Export.ModelRam
