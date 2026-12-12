/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg16Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem sVESeg16_eq (pc : Int) (w : BitVec 32) :
    __DecodeA64_SVE__seg16 pc w = compileSites (pure true) (sVESeg16Sites w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
