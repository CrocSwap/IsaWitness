/- SPDX-License-Identifier: Apache-2.0 -/
module

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- A stable source name in one model tree. Clause rank belongs to dispatch,
not to identity. This pin has no duplicate names within a group. -/
structure Key (model : String) where
  group : String
  root : String
  deriving DecidableEq

end
end IsaWitness.Std.RegistryV2
