/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- X includes the word, profile and entry state, also on re-entry.
The source relation and terminal semantics come from the model. -/
structure Decoder (X K R : Type) where
  select : X → Option K
  source : X → Option K → Prop
  terminal : X → Prop
  approved : X → K → R → Prop

end
end IsaWitness.Std.RegistryV2
