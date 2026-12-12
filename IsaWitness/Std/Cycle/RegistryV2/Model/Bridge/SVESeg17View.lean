/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg17Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg17Routes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem sVESeg17_view (real : Type) [SailReal real] (w : BitVec 32) :
    view (sVESeg17Sites real w) = tests w sVESeg17Routes := by
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
