/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacyEntry
public import IsaWitness.Std.Cycle.RegistryV2.WordResult
public import IsaWitness.Std.Cycle.RegistryV2.Effects
public import IsaWitness.Std.Cycle.RegistryV2.Lookup

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
@[expose] public section

open IsaWitness.Std.RegistryV2.Sve

/-- The legacy row survives with its own payload and effect bounds. Execution
at encoded fields uses only the original user-readiness condition. -/
def LegacyCovered (group : Form → String) (inv : InventoryWitnesses)
    (rows : Snapshot (fun k : Key model => Entry k) Empty) (f : Form) : Prop :=
  ∃ w, inv f = some w ∧ lookup rows (legacyKey group f) = some (legacyEntry group f w) ∧
    Effects (legacyEntry group f w).program ∧
    ∀ (s : State), UserReady f s → ∀ x : w.spec.Fields,
      WordResult (legacyEntry group f w) (w.spec.encode x) s

end
end IsaWitness.Std.RegistryV2.Bind
