/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryDecoder
public import IsaWitness.Std.Cycle.RegistryV2.Retry

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
@[expose] public section

/-- All first-to-retry pairs, independently of whether execution raises SEE.
Readiness here is classifier agreement at both witnessed forms. -/
def retryRelation : Retry (X := RetryQuery) FormWitness where
  edge x k y _ := ∃ w, x = .initial w ∧ y = .above w k.seeIndex
  ready x k _ y j _ := retryDecoder.source x (some k) ∧ retryDecoder.source y (some j)

end
end IsaWitness.Std.RegistryV2.Bind
