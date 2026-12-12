/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg15Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.FirstCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem dataProcFPSIMDSeg15_first (pc : Int) (w : BitVec 32) (s : SequentialState Regs oracleChoiceSource) :
    __DecodeA64_DataProcFPSIMD__seg15 pc w s =
      resumeSite terminal (firstSite (Register.SEE.get s.regs) (dataProcFPSIMDSeg15Sites w)) s := by
  rw [dataProcFPSIMDSeg15_eq]
  exact first_correct _ _ _

end
end IsaWitness.Std.Cycle.RegistryV2.Model
