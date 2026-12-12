/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Select
public import IsaWitness.Std.Cycle.RegistryV2.Model.Dispatch

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Unconditional equality of Sail actions, including the residual group. -/
theorem route (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64 (real := real) pc w = dispatch real pc w (select w) := by
  unfold select
  simp only [apply_ite (dispatch real pc w)]
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
