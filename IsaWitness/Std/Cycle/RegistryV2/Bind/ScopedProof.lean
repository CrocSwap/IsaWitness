/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedInventory
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedRetry
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedPartition
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Origin

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open IsaWitness.Std.Cycle.Proof

theorem scoped_lookup (k : Key model) :
    lookup (scopedInventory fullInventory bundle) k =
      lookup (both pinnedGroup fullInventory bundle) k := by
  by_cases h : k = omitted
  · subst k
    have missing : lookup (both pinnedGroup fullInventory bundle) omitted = none := by
      cases he : lookup (both pinnedGroup fullInventory bundle) omitted with
      | none => rfl
      | some e =>
        obtain ⟨q, hit⟩ := pinned_origin he
        exact False.elim (((present_iff hit).mp ⟨e, he⟩) rfl)
    rw [missing]
    simp [lookup, scopedInventory]
  · have row : scopedInventory fullInventory bundle k =
        (lookup (both pinnedGroup fullInventory bundle) k).map .enabled :=
      ite_eq_right h
    generalize he : lookup (both pinnedGroup fullInventory bundle) k = result at row ⊢
    unfold lookup
    rw [row]
    cases result <;> rfl

theorem scoped_coverage : Coverage scopedDecoder (scopedInventory fullInventory bundle) := by
  intro x k hit
  change (keyedDecoder Empty pinnedGroup true).select x.query = some k at hit
  by_cases h : k = omitted
  · exact .inr ⟨.fsqrt, ite_eq_left h, h⟩
  · rw [scoped_lookup]
    exact .inl ((present_iff hit).mpr h)

theorem scoped_realized : Realized scopedDecoder (scopedInventory fullInventory bundle) := by
  intro k e h
  rw [scoped_lookup] at h
  obtain ⟨q, hit⟩ := pinned_origin h
  have source := (paths q _).mpr hit
  exact ⟨⟨q, k, source⟩, source⟩

theorem scoped_retry :
    RetryWitnessed scopedDecoder scopedRetry (scopedInventory fullInventory bundle) := by
  intro x k y j edge hx hy e he
  rw [scoped_lookup] at he
  rw [scoped_lookup]
  exact pinned_retry x.query k y.query j edge hx hy e he

end Bind

end
end IsaWitness.Std.RegistryV2
