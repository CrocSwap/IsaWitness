/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Decoder
public import IsaWitness.Std.Cycle.RegistryV2.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Every selected slot is occupied. Exclusions require approval at this entry. -/
def Coverage {X K R : Type} {P : K → Type u} (d : Decoder X K R)
    (s : Snapshot P R) : Prop :=
  ∀ x k, d.select x = some k →
    (∃ p, lookup s k = some p) ∨ (∃ r, s k = some (.excluded r) ∧ d.approved x k r)

end
end IsaWitness.Std.RegistryV2
