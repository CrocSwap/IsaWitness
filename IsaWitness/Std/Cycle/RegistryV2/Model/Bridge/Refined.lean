/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Aligned

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

def Refined (f : Form) (mask value : BitVec 32) : Prop :=
  ∀ (real : Type) [SailReal real] (w : BitVec 32) (see : Int),
    matchesForm f w = true → FromFloor f.seeFloor see → see < f.seeIndex →
      w &&& mask = value → (choose real w see (select w)).map Prod.fst = some f.seeIndex

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
