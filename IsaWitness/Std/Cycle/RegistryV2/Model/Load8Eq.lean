/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load8Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem load8_eq (pc : Int) (w : BitVec 32) :
    __DecodeA64_LoadStore__seg8 pc w = compileSites terminal (load8Sites w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
