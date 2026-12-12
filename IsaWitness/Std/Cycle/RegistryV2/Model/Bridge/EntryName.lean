/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.LegacyName
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.PatternName
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Origin
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PatternEntry

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.RegistryV2.Bind
namespace Bridge

/-- Recover the complete pinned group and root of any enabled row.
This identity needs neither a classifier hit nor a machine state. -/
theorem entry_name {k : Key model} {e : Entry k}
    (row : lookup (both pinnedGroup fullInventory bundle) k = some e) :
    nameAt e.descriptor.seeIndex = some k := by
  by_cases hk : k ∈ keys
  · obtain ⟨_, t, ht, _, eq⟩ := key_realized (R := Empty) hk
    have keyeq : t.key = k := Option.some.inj eq
    subst k
    obtain ⟨e', he, hd, _⟩ := pattern_entry (base := keyedInventory pinnedGroup fullInventory) bundle ht
    have h := Option.some.inj (he.symm.trans row)
    subst e'
    rw [hd]
    exact pattern_name ht
  · have hit := row
    unfold both at hit
    rw [lookup_outside bundle hk] at hit
    unfold keyedInventory at hit
    obtain ⟨f, _, rfl⟩ := embed_origin hit
    unfold both at row
    rw [installed_lookup (legacyKey_injective pinnedGroup)] at row
    obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp row
    exact legacy_name f

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
