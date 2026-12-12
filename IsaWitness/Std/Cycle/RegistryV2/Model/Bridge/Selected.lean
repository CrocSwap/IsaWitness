/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.ChooseCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Partition

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace Bridge

theorem selected (real : Type) [SailReal real] (pc : Int) (w : BitVec 32)
    (s : SequentialState Regs oracleChoiceSource) :
    ArmFull.Functions.__DecodeA64 (real := real) pc w s =
      execute (choose real w (Register.SEE.get s.regs) (select w)) s := by
  rw [partition]
  exact choose_correct real w _ s

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
