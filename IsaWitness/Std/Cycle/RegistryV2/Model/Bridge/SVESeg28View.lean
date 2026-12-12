/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg28Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg28Routes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem sVESeg28_view (w : BitVec 32) :
    view (sVESeg28Sites w) = tests w sVESeg28Routes := by
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
