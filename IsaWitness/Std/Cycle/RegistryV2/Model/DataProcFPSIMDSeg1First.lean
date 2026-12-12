/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg1Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.FirstCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem dataProcFPSIMDSeg1_first (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) (s : SequentialState Regs oracleChoiceSource) :
    __DecodeA64_DataProcFPSIMD__seg1 (real := real) pc w s =
      resumeSite (pure true) (firstSite (Register.SEE.get s.regs) (dataProcFPSIMDSeg1Sites real w)) s := by
  rw [dataProcFPSIMDSeg1_eq]
  exact first_correct _ _ _

end
end IsaWitness.Std.Cycle.RegistryV2.Model
