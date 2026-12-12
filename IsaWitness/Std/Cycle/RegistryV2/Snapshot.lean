/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Row

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Immutable, keyed by the pinned decoder rather than registration order.
The payload type is allowed to depend on the slot. -/
abbrev Snapshot {K : Type} (P : K → Type u) (R : Type) :=
  (k : K) → Option (Row (P k) R)

end
end IsaWitness.Std.RegistryV2
