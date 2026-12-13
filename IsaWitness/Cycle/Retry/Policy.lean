/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Parameters of the per-class statement. Each release fixes these predicates
independently of any proof provider or registry membership decision. -/
structure Policy {K : Type} (P : K → Type u) where
  region : (k : K) → P k → Prop
  footprint : (k : K) → P k → Prop
  outcomes : (k : K) → P k → Prop
  census : (k : K) → P k → Prop
  draws : (k : K) → P k → Prop
  encProgs : (k : K) → P k → Prop

end
end IsaWitness.Std.RegistryV2
