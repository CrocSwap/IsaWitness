/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcRegSites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

theorem dataProcReg_eq (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64_DataProcReg (real := real) pc w = compileSites terminal (dataProcRegSites real w) := by
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
