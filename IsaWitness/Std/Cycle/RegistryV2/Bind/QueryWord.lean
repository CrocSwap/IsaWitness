/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryQuery

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

def Bind.RetryQuery.word : Bind.RetryQuery → BitVec 32
  | .initial w => w
  | .above w _ => w

end
end IsaWitness.Std.RegistryV2
