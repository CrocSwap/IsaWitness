/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunSite
public import IsaWitness.Std.Cycle.RegistryV2.Model.Chain
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace Bridge

/-- The first active source site. A hit retains its actual handler and the
continuation specified by Sail. A miss at the last segment has no rank. -/
def winner (see : Int) (last : List (Site Unit)) :
    List (List (Site Bool)) → Option (Int × SailM Unit)
  | [] => (firstSite see last).map fun c => (c.rank, resumeSite terminal (some c))
  | cs :: rest =>
    match firstSite see cs with
    | none => winner see last rest
    | some c =>
      some (c.rank, chain (runSite terminal last)
        (resumeSite (pure true) (some c) :: rest.map (runSite (pure true))))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
