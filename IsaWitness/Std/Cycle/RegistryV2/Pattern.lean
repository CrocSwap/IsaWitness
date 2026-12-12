/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Descriptor

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- A named mask and value for ordered word classification. A hit alone
does not establish readiness, absence of reserved subcubes or execution. -/
structure Pattern (model : String) where
  key : Key model
  descriptor : Descriptor key

end
end IsaWitness.Std.RegistryV2
