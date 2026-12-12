/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacyEntry
public import IsaWitness.Std.Cycle.RegistryV2.Bind.InvDefs
public import IsaWitness.Std.Cycle.RegistryV2.Embed
public import IsaWitness.Std.Cycle.AllForms.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

/-- The inventory's full key, not the bit pattern or list position, identifies a row. -/
def keyedInventory (group : Form → String) (inv : InventoryWitnesses) :
    Snapshot (fun k : Key model => Entry k) Empty :=
  embed allForms (legacyKey group) (legacyEntry group) (Inv.snapshot inv)

end Bind

end
end IsaWitness.Std.RegistryV2
