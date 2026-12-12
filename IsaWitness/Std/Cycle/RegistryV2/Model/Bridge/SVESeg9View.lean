/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg9Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg9Routes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem sVESeg9_view (w : BitVec 32) :
    view (sVESeg9Sites w) = tests w sVESeg9Routes := by
  simp only [tests, sVESeg9Routes, List.map_cons, List.map_nil, Guard.test, BitVec.extractLsb'_eq_self]
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
