/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg19Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg19Routes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem sVESeg19_view (w : BitVec 32) :
    view (sVESeg19Sites w) = tests w sVESeg19Routes := by
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
