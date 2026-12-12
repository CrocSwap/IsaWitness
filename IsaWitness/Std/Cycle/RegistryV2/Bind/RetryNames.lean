/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Keys
public import IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Base.Inventory.Defs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.RegistryV2.Sve
set_option maxRecDepth 8192

private theorem oldNames : allForms.all (fun f => keys.all (fun k => f.name != k.root)) = true := by
  decide +kernel

theorem legacyKey_outside (group : Form → String) {f : Form} (hf : f ∈ allForms) :
    legacyKey group f ∉ keys := by
  intro hk
  exact (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp oldNames f hf) _ hk)) rfl

end
end IsaWitness.Std.RegistryV2.Bind
