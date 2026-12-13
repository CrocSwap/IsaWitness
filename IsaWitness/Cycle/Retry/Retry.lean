/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- The relation ranges over *all* required classifier pairs, independently
of the snapshot and of whether a particular execution raises SEE. -/
structure Retry {X K : Type} (P : K → Type u) where
  edge : X → K → X → K → Prop
  ready : (x : X) → (k : K) → P k → (y : X) → (j : K) → P j → Prop

end
end IsaWitness.Std.RegistryV2
