/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacyEntry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

/-- Both queried keys agree with V1 classification at the exact projected
witnesses. There is no claim here about terminals or execution readiness. -/
def agreement (group : Form → String) (x : RetryQuery) (k : Key model) (e : Entry k)
    (y : RetryQuery) (j : Key model) (t : Entry j) : Prop :=
  (∃ f w, retryDecoder.source x (some f) ∧ legacyKey group f = k ∧
    HEq (legacyEntry group f w) e) ∧
  (∃ f w, retryDecoder.source y (some f) ∧ legacyKey group f = j ∧
    HEq (legacyEntry group f w) t)

end Bind

end
end IsaWitness.Std.RegistryV2
