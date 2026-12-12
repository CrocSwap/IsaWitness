/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg11Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem sVESeg11_eq (pc : Int) (w : BitVec 32) :
    __DecodeA64_SVE__seg11 pc w = compileSites (pure true) (sVESeg11Sites w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
