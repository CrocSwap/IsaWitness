/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- A consumer states only the local requirement on an actual selected payload. -/
def Census {K R : Type} {P : K → Type u} (s : Snapshot P R)
    (requirement : (k : K) → P k → Prop) : Prop :=
  ∀ k p, lookup s k = some p → requirement k p

end
end IsaWitness.Std.RegistryV2
