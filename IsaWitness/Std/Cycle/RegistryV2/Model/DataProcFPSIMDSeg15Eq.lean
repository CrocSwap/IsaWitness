/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg15Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem dataProcFPSIMDSeg15_eq (pc : Int) (w : BitVec 32) :
    __DecodeA64_DataProcFPSIMD__seg15 pc w = compileSites terminal (dataProcFPSIMDSeg15Sites w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
