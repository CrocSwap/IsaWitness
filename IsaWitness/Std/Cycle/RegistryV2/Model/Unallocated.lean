/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Route
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem unallocated (real : Type) [SailReal real] (pc : Int) (w : BitVec 32)
    (h : select w = .unallocated1 ∨ select w = .unallocated2) :
    __DecodeA64 (real := real) pc w = terminal := by
  rw [route]
  rcases h with h | h <;> rw [h] <;> rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
