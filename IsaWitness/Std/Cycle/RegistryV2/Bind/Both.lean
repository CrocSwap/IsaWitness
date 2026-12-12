/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.KeyedInventory
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Install

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

/-- Both inventories in a single typed key space. The V1 omission is still
absent. A consumer that needs an explicit scope row must supply one. -/
def both (group : Form → String) (inv : InventoryWitnesses) (p : Programs) :
    Snapshot (fun k : Key model => Entry k) Empty :=
  install (keyedInventory group inv) p

end Bind

end
end IsaWitness.Std.RegistryV2
