/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Retry.Snapshot
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Base.Interface.Classify

/-! # RegistryV2: an inventory as a snapshot (definitions only, H6) -/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.RegistryV2.Inv
set_option autoImplicit false

@[expose] public section

/-- An inventory as a registry snapshot keyed by form. Every present witness is enabled and
nothing is excluded
(`Empty`); a missing form stays missing, so coverage needs explicit scope rows. -/
def snapshot (inv : InventoryWitnesses) : Snapshot FormWitness Empty := fun f => (inv
    f).map .enabled

end

end IsaWitness.Std.RegistryV2.Inv
