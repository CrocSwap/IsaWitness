/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg1Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg1Routes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem sVESeg1_view (real : Type) [SailReal real] (w : BitVec 32) :
    view (sVESeg1Sites real w) = tests w sVESeg1Routes := by
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
