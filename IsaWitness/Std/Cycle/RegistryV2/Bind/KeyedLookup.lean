/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.KeyedInventory
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Membership
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryNames
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Embed
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Coverage

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

variable {group : Form → String} {inv : InventoryWitnesses}

theorem keyed_lookup (inj : Function.Injective (legacyKey group)) (f : Form) :
    lookup (keyedInventory group inv) (legacyKey group f) =
      (inv f).map (legacyEntry group f) := by
  unfold keyedInventory
  rw [lookup_embed inj (mem_domain f)]
  unfold lookup Inv.snapshot
  cases inv f <;> rfl

theorem outside_sve {k : Key model} (hk : k ∈ keys) :
    lookup (keyedInventory group inv) k = none := by
  cases h : lookup (keyedInventory group inv) k with
  | none => rfl
  | some e =>
    unfold keyedInventory at h
    obtain ⟨f, hf, eq⟩ := embed_origin h
    exact False.elim (legacyKey_outside group hf (eq.symm ▸ hk))

theorem installed_lookup (inj : Function.Injective (legacyKey group)) (f : Form) (p : Programs) :
    lookup (install (keyedInventory group inv) p) (legacyKey group f) =
      (inv f).map (legacyEntry group f) := by
  rw [lookup_outside p (legacyKey_outside group (mem_domain f)), keyed_lookup inj]

theorem preserve_keyed (p : Programs) {k : Key model} {e : Entry k}
    (h : lookup (keyedInventory group inv) k = some e) :
    lookup (install (keyedInventory group inv) p) k = some e :=
  preserve_enabled p (fun _ hk => outside_sve hk) h

end Bind

end
end IsaWitness.Std.RegistryV2
