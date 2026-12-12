/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Choose
public import IsaWitness.Std.Cycle.RegistryV2.Model.Select
public import IsaWitness.Std.Cycle.AllForms.Defs
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

/-- A matching word at a permitted SEE level selects this source rank.
This statement includes every possible operand value and SailReal carrier. -/
def Aligned (f : Form) : Prop :=
  ∀ (real : Type) [SailReal real] (w : BitVec 32) (see : Int),
    matchesForm f w = true → FromFloor f.seeFloor see → see < f.seeIndex →
      (choose real w see (select w)).map Prod.fst = some f.seeIndex

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
