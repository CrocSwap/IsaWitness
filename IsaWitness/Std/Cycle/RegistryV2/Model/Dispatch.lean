/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Group
public import ArmFull.Fn.M1554

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Invoke the actual model group without simplifying its state or result. -/
def dispatch (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) : Group → SailM Unit
  | .reserved => __DecodeA64_Reserved pc w
  | .sme => __DecodeA64_SME (real := real) pc w
  | .unallocated1 => __DecodeA64_Unallocated1 pc w
  | .sve => __DecodeA64_SVE (real := real) pc w
  | .unallocated2 => __DecodeA64_Unallocated2 pc w
  | .dataProcImm => __DecodeA64_DataProcImm pc w
  | .branchExcSys => __DecodeA64_BranchExcSys pc w
  | .loadStore => __DecodeA64_LoadStore pc w
  | .dataProcReg => __DecodeA64_DataProcReg (real := real) pc w
  | .dataProcFPSIMD => __DecodeA64_DataProcFPSIMD (real := real) pc w

end
end IsaWitness.Std.Cycle.RegistryV2.Model
