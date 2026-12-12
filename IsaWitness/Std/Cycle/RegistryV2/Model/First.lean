/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.SpecializationV1

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

def firstSite {α : Type} (see : Int) (cs : List (Site α)) : Option (Site α) :=
  cs.find? fun c => c.pattern && see <b c.rank

end
end IsaWitness.Std.Cycle.RegistryV2.Model
