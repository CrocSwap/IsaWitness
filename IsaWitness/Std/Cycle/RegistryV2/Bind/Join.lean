/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacyEntry
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Keys

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

/-- The eight new slots use their own policy. Every other enabled slot must
exhibit the original witness, matching both the exact key and dependent payload. -/
def join (group : Form → String) (old : (f : Form) → FormWitness f → Prop)
    (added : (k : Key model) → Entry k → Prop) (k : Key model) (e : Entry k) : Prop :=
  (k ∈ keys → added k e) ∧
  (k ∉ keys → ∃ f w, legacyKey group f = k ∧ HEq (legacyEntry group f w) e ∧ old f w)

end Bind

end
end IsaWitness.Std.RegistryV2
