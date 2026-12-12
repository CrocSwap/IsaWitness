/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg25Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem sVESeg25_eq (pc : Int) (w : BitVec 32) :
    __DecodeA64_SVE__seg25 pc w = compileSites (pure true) (sVESeg25Sites w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
