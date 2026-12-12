/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load6Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Compile

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

private theorem nested (a b : Bool) (k : SailM Bool) :
    (if a then (if b then k else pure false) else pure false) =
    (if a && b then k else pure false) := by
  cases a <;> rfl

theorem load6_eq (pc : Int) (w : BitVec 32) :
    __DecodeA64_LoadStore__seg6 pc w = compileSites (pure true) (load6Sites w) := by
  unfold __DecodeA64_LoadStore__seg6
  simp only [nested]
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
