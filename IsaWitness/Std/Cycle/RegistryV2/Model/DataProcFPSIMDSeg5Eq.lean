/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg5Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem dataProcFPSIMDSeg5_eq (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64_DataProcFPSIMD__seg5 (real := real) pc w = compileSites (pure true) (dataProcFPSIMDSeg5Sites real w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
