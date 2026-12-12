/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- One ordered test. The guard includes group, feature and word checks.
Entry state and profile are part of X. -/
structure Clause (X K : Type) where
  key : K
  see : Int
  guard : X → Bool

end
end IsaWitness.Std.RegistryV2
