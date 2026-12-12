/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

def keys : List (Key model) :=
  [cntbKey, dupKey, ptrueKey, whileloKey, ld1bBiKey, ld1bBrKey, st1bBiKey, st1bBrKey]

end Sve

end
end IsaWitness.Std.RegistryV2
