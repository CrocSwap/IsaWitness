/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunSite
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal
public import IsaWitness.Std.Cycle.RegistryV2.Model.Chain
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load0Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load1Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load2Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load3Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load4Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load5Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load6Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load7Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load8Sites

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

def loadStoreRun (w : BitVec 32) : SailM Unit :=
  chain (runSite terminal (load8Sites w)) [
    runSite (pure true) (load0Sites w),
    runSite (pure true) (load1Sites w),
    runSite (pure true) (load2Sites w),
    runSite (pure true) (load3Sites w),
    runSite (pure true) (load4Sites w),
    runSite (pure true) (load5Sites w),
    runSite (pure true) (load6Sites w),
    runSite (pure true) (load7Sites w)]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
