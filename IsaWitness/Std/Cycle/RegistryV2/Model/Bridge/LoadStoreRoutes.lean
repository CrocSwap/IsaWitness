/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load0Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load1Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load2Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load3Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load4Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load5Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load6Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load7Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load8Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def loadStoreRoutes : List Route :=
  load0Routes ++
  load1Routes ++
  load2Routes ++
  load3Routes ++
  load4Routes ++
  load5Routes ++
  load6Routes ++
  load7Routes ++
  load8Routes

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
