/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- An occupied decoder slot. A missing slot and an explicit exclusion are distinct. -/
inductive Row (Payload : Type u) (Reason : Type) where
  | enabled (value : Payload)
  | excluded (reason : Reason)

end
end IsaWitness.Std.RegistryV2
