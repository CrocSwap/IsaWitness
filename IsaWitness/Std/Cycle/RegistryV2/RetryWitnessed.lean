/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Decoder
public import IsaWitness.Std.Cycle.RegistryV2.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.Retry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Recompute selection at both ends. A scoped destination never suffices. -/
def RetryWitnessed {X K R : Type} {P : K → Type u} (d : Decoder X K R)
    (a : Retry (X := X) P) (s : Snapshot P R) : Prop :=
  ∀ x k y j, a.edge x k y j → d.select x = some k → d.select y = some j →
    ∀ p, lookup s k = some p → ∃ q, lookup s j = some q ∧ a.ready x k p y j q

end
end IsaWitness.Std.RegistryV2
