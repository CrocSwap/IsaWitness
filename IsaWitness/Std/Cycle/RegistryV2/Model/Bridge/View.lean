/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail
namespace Bridge

def view {α : Type} (cs : List (Site α)) : List (Bool × Int) :=
  cs.map fun c => (c.pattern, c.rank)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
