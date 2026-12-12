/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Program

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- A named payload can carry its own field type without extending an enumeration. -/
structure Entry {model : String} (k : Key model) where
  descriptor : Descriptor k
  program : Program descriptor

end
end IsaWitness.Std.RegistryV2
