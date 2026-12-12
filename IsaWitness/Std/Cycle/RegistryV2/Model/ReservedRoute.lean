/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Route
public import IsaWitness.Std.Cycle.RegistryV2.Model.Reserved

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem reserved_route (real : Type) [SailReal real] (pc : Int) (w : BitVec 32)
    (s : SequentialState Regs oracleChoiceSource) (h : select w = .reserved) :
    __DecodeA64 (real := real) pc w s =
      if reservedHit w (Register.SEE.get s.regs) then reservedAction w s else terminal s := by
  rw [route, h]
  exact reserved pc w s

end
end IsaWitness.Std.Cycle.RegistryV2.Model
