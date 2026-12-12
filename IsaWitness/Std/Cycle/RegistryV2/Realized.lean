/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Decoder
public import IsaWitness.Std.Cycle.RegistryV2.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Each enabled slot has an actual entry point. -/
def Realized {X K R : Type} {P : K → Type u} (d : Decoder X K R)
    (s : Snapshot P R) : Prop :=
  ∀ k p, lookup s k = some p → ∃ x, d.source x (some k)

end
end IsaWitness.Std.RegistryV2
