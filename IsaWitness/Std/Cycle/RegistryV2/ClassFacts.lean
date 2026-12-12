/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Policy

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- The local part of a class certificate. Inter-slot edges are checked separately. -/
structure ClassFacts {K : Type} {P : K → Type u} (policy : Policy P) (k : K) (p : P k) : Prop where
  region : policy.region k p
  footprint : policy.footprint k p
  outcomes : policy.outcomes k p
  census : policy.census k p
  draws : policy.draws k p
  encProgs : policy.encProgs k p

end
end IsaWitness.Std.RegistryV2
