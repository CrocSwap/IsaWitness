/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.ImmEq
public import IsaWitness.Std.Cycle.RegistryV2.Model.FirstCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem imm_first (pc : Int) (w : BitVec 32) (s : SequentialState Regs oracleChoiceSource) :
    __DecodeA64_DataProcImm pc w s =
      resumeSite terminal (firstSite (Register.SEE.get s.regs) (immSites w)) s := by
  rw [imm_eq]
  exact first_correct _ _ _

end
end IsaWitness.Std.Cycle.RegistryV2.Model
