/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg0Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg1Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg2Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg3Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg4Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg5Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg6Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg7Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg8Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg9Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg10Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg11Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg12Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg13Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg14Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg15Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg16Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg17Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg18Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg19Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg20Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg21Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg22Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg23Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg24Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg25Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg26Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg27Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg28Routes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sveRoutes : List Route :=
  sVESeg0Routes ++
  sVESeg1Routes ++
  sVESeg2Routes ++
  sVESeg3Routes ++
  sVESeg4Routes ++
  sVESeg5Routes ++
  sVESeg6Routes ++
  sVESeg7Routes ++
  sVESeg8Routes ++
  sVESeg9Routes ++
  sVESeg10Routes ++
  sVESeg11Routes ++
  sVESeg12Routes ++
  sVESeg13Routes ++
  sVESeg14Routes ++
  sVESeg15Routes ++
  sVESeg16Routes ++
  sVESeg17Routes ++
  sVESeg18Routes ++
  sVESeg19Routes ++
  sVESeg20Routes ++
  sVESeg21Routes ++
  sVESeg22Routes ++
  sVESeg23Routes ++
  sVESeg24Routes ++
  sVESeg25Routes ++
  sVESeg26Routes ++
  sVESeg27Routes ++
  sVESeg28Routes

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
