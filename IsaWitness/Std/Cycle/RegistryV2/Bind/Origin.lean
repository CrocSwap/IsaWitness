/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.AllSelected
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Presence
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Realized
import all IsaWitness.Std.Cycle.OutcomeDefs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open IsaWitness.Std.Cycle.Proof

theorem old_query (f : Form) :
    (keyedDecoder Empty pinnedGroup true).select (.above f.witness (f.seeIndex - 1)) =
      some (legacyKey pinnedGroup f) := by
  simp [keyedDecoder, select_above, all_selected]

theorem new_query {k : Key model} (hk : k ∈ keys) :
    ∃ q, (keyedDecoder Empty pinnedGroup true).select q = some k := by
  obtain ⟨q, t, ht, ha, eq⟩ := key_realized (R := Empty) hk
  have miss : classifyFormAbove q.floor q.word = none := by
    cases h : classifyFormAbove q.floor q.word with
    | none => rfl
    | some f =>
      have hm := List.find?_some h
      simp only [Bool.and_eq_true] at hm
      exact False.elim (legacy_apart (mem_domain f) ht hm.2 ha)
  refine ⟨.above q.word q.floor, ?_⟩
  simp only [keyedDecoder, select_above, miss, Option.map_none, ite_true]
  exact (pattern_first masks_separated ht ha).trans eq

theorem pinned_origin {k : Key model} {e : Entry k}
    (hit : lookup (both pinnedGroup fullInventory bundle) k = some e) :
    ∃ q, (keyedDecoder Empty pinnedGroup true).select q = some k := by
  by_cases hk : k ∈ keys
  · exact new_query hk
  unfold both at hit
  rw [lookup_outside bundle hk] at hit
  unfold keyedInventory at hit
  obtain ⟨f, _, rfl⟩ := embed_origin hit
  exact ⟨_, old_query f⟩

end Bind

end
end IsaWitness.Std.RegistryV2
