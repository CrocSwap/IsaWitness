/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Choose
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankSearch

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

def TableLaw (g : Group) (rs : List Route) : Prop :=
  ∀ (real : Type) [SailReal real] (w : BitVec 32) (see : Int),
    (choose real w see g).map Prod.fst = rankSearch see (tests w rs)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
