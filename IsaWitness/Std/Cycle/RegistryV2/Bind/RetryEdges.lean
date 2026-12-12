/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys
public import IsaWitness.Std.Cycle.RegistryV2.Retry
public import IsaWitness.Std.Cycle.RegistryV2.Entry

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
@[expose] public section

open IsaWitness.Std.RegistryV2.Sve

/-- Require all first-to-above pairs at the first form's SEE index.
Readiness is supplied by the consumer and is identical on both registries. -/
def keyedRetry (group : Form → String) (enable : Bool)
    (ready : RetryQuery → (k : Key model) → Entry k →
      RetryQuery → (j : Key model) → Entry j → Prop) :
    Retry (X := RetryQuery) (fun k : Key model => Entry k) where
  edge x k y _ := ∃ w, x = .initial w ∧
    ((∃ f, classifyForm w = some f ∧ k = legacyKey group f ∧ y = .above w f.seeIndex) ∨
     (enable = true ∧ ∃ p ∈ patterns, p.active w (-1) ∧ k = p.key ∧
        y = .above w p.descriptor.seeIndex))
  ready := ready

end
end IsaWitness.Std.RegistryV2.Bind
