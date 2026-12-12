/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Route
public import IsaWitness.Std.Cycle.RegistryV2.Model.ResolveCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Equality of full Sail actions for all inputs, including faults and
end-of-decode exceptions. No readiness or classifier premise. -/
theorem partition (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) :
    __DecodeA64 (real := real) pc w = resolve real w (select w) :=
  (route real pc w).trans (resolve_correct real pc w (select w))

end
end IsaWitness.Std.Cycle.RegistryV2.Model
