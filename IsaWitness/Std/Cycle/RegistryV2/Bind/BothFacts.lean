/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Join
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Both
public import IsaWitness.Std.Cycle.RegistryV2.Bind.KeyedLookup
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Preserve
public import IsaWitness.Std.Cycle.RegistryV2.ClassFacts
public import IsaWitness.Std.Cycle.RegistryV2.LocalPolicy

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

variable {group : Form → String} {inv : InventoryWitnesses} {p : Programs}
variable {A B C : (f : Form) → FormWitness f → Prop}
variable {D E F : (k : Key model) → Entry k → Prop}

theorem lookup_inside {k : Key model} (hk : k ∈ keys) :
    lookup (both group inv p) k =
      lookup (install (fun _ => none : Snapshot (fun j : Key model => Entry j) Empty) p) k := by
  unfold both
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [lookup_cntb, lookup_cntb]
  · rw [lookup_dup, lookup_dup]
  · rw [lookup_ptrue, lookup_ptrue]
  · rw [lookup_whilelo, lookup_whilelo]
  · rw [lookup_ld1bBi, lookup_ld1bBi]
  · rw [lookup_ld1bBr, lookup_ld1bBr]
  · rw [lookup_st1bBi, lookup_st1bBi]
  · rw [lookup_st1bBr, lookup_st1bBr]

theorem both_facts (inj : Function.Injective (legacyKey group))
    (ha : Census (Inv.snapshot inv) A) (hb : Census (Inv.snapshot inv) B)
    (hc : Census (Inv.snapshot inv) C)
    (added : Census (install (fun _ => none : Snapshot (fun j : Key model => Entry j) Empty) p)
      (ClassFacts (localPolicy D E F))) :
    Census (both group inv p)
      (ClassFacts (localPolicy (join group A D) (join group B E) (join group C F))) := by
  intro k e hit
  by_cases inside : k ∈ keys
  · rw [lookup_inside inside] at hit
    have h := added k e hit
    exact ⟨h.region, h.footprint, h.outcomes,
      ⟨fun _ => h.census, fun hn => False.elim (hn inside)⟩,
      ⟨fun _ => h.draws, fun hn => False.elim (hn inside)⟩,
      ⟨fun _ => h.encProgs, fun hn => False.elim (hn inside)⟩⟩
  unfold both at hit
  rw [lookup_outside p inside] at hit
  unfold keyedInventory at hit
  obtain ⟨f, mem, rfl⟩ := embed_origin hit
  rw [lookup_embed inj mem] at hit
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨region_ofWitness model (group f) w, effects_ofWitness model (group f) w,
    step_ofWitness model (group f) w,
    ⟨fun h => False.elim (inside h), fun _ => ⟨f, w, rfl, HEq.rfl, ha f w hw⟩⟩,
    ⟨fun h => False.elim (inside h), fun _ => ⟨f, w, rfl, HEq.rfl, hb f w hw⟩⟩,
    ⟨fun h => False.elim (inside h), fun _ => ⟨f, w, rfl, HEq.rfl, hc f w hw⟩⟩⟩

end Bind

end
end IsaWitness.Std.RegistryV2
