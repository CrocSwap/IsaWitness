/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg4Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.FirstCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem sMESeg4_first (pc : Int) (w : BitVec 32) (s : SequentialState Regs oracleChoiceSource) :
    __DecodeA64_SME__seg4 pc w s =
      resumeSite (pure true) (firstSite (Register.SEE.get s.regs) (sMESeg4Sites w)) s := by
  rw [sMESeg4_eq]
  exact first_correct _ _ _

end
end IsaWitness.Std.Cycle.RegistryV2.Model
