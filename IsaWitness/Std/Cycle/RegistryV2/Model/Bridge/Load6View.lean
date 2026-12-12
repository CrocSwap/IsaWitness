/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load6Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load6Routes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem load6_view (w : BitVec 32) :
    view (load6Sites w) = tests w load6Routes := by
  have nested :
      (!(if (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb (BitVec.slice w 0 5) 4 3) == 3#2)
          then true else false)) = (!(w.extractLsb' 3 2 == 3#2)) := by
    change (!(if ((w.extractLsb' 0 5).extractLsb' 3 2 == 3#2) then true else false)) = _
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    cases (w.extractLsb' 3 2 == 3#2) <;> rfl
  simp only [load6Sites, nested]
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
