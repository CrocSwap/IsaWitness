/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Omission
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Both
public import IsaWitness.Std.Cycle.RegistryV2.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

/-- Attach the one named scope reason. All other missing entries stay missing. -/
def scopedInventory (inv : InventoryWitnesses) (p : Programs) :
    Snapshot (fun k : Key model => Entry k) Omission :=
  fun k => if k = omitted then some (.excluded .fsqrt)
    else (lookup (both pinnedGroup inv p) k).map .enabled

end Bind

end
end IsaWitness.Std.RegistryV2
