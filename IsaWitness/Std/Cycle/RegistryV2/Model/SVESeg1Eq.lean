/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg1Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem sVESeg1_eq (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64_SVE__seg1 (real := real) pc w = compileSites (pure true) (sVESeg1Sites real w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
