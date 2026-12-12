/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryQuery
public import IsaWitness.Std.Cycle.RegistryV2.First
public import IsaWitness.Std.Cycle.RegistryV2.Decoder
public import IsaWitness.Std.Cycle.OutcomeDefs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
@[expose] public section

/-- Classifier projection only. No terminal semantics or exclusions are certified here.
The no-target cases (undefined and unallocated hint) stay in the cycle proof. -/
def retryDecoder : Decoder RetryQuery Form Empty where
  select
    | .initial w => firstActive w (-1) (allForms.map fun f => ⟨f, 0, matchesForm f⟩)
    | .above w floor => firstActive w floor (allForms.map fun f => ⟨f, f.seeIndex, matchesForm f⟩)
  source
    | .initial w, out => classifyForm w = out
    | .above w floor, out => classifyFormAbove floor w = out
  terminal := fun _ => False
  approved := fun _ _ r => nomatch r

end
end IsaWitness.Std.RegistryV2.Bind
