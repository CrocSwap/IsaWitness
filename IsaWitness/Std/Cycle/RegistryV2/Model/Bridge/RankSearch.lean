/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail
namespace Bridge

def rankSearch (see : Int) : List (Bool × Int) → Option Int
  | [] => none
  | (ok, rank) :: rest =>
    if ok && see <b rank then some rank else rankSearch see rest

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
