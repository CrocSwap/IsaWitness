/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem tests_append (w : BitVec 32) (xs ys : List Route) :
    tests w (xs ++ ys) = tests w xs ++ tests w ys :=
  List.map_append

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
