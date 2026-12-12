/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.BranchExcSysSites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.BranchExcSysRoutes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem branchExcSys_view (w : BitVec 32) :
    view (branchExcSysSites w) = tests w branchExcSysRoutes := by
  simp only [tests, branchExcSysRoutes, List.map_cons, List.map_nil, Guard.test, BitVec.extractLsb'_eq_self]
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
