/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def tests (w : BitVec 32) (rs : List Route) : List (Bool × Int) :=
  rs.map fun r => (r.guard.test w, r.see)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
