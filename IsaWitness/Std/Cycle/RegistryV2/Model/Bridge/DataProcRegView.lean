/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcRegSites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcRegRoutes

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem dataProcReg_view (real : Type) [SailReal real] (w : BitVec 32) :
    view (dataProcRegSites real w) = tests w dataProcRegRoutes := by
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
