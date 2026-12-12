/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunSite
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal
public import IsaWitness.Std.Cycle.RegistryV2.Model.Chain
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg0Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg1Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg2Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg3Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg4Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg5Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg6Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg7Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg8Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg9Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg10Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg11Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg12Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg13Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg14Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg15Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg16Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg17Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg18Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg19Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg20Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg21Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg22Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg23Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg24Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg25Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg26Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg27Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVESeg28Sites

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

def sveRun (real : Type) [SailReal real] (w : BitVec 32) : SailM Unit :=
  chain (runSite terminal (sVESeg28Sites w)) [
    runSite (pure true) (sVESeg0Sites real w),
    runSite (pure true) (sVESeg1Sites real w),
    runSite (pure true) (sVESeg2Sites real w),
    runSite (pure true) (sVESeg3Sites real w),
    runSite (pure true) (sVESeg4Sites real w),
    runSite (pure true) (sVESeg5Sites w),
    runSite (pure true) (sVESeg6Sites w),
    runSite (pure true) (sVESeg7Sites w),
    runSite (pure true) (sVESeg8Sites w),
    runSite (pure true) (sVESeg9Sites w),
    runSite (pure true) (sVESeg10Sites real w),
    runSite (pure true) (sVESeg11Sites w),
    runSite (pure true) (sVESeg12Sites w),
    runSite (pure true) (sVESeg13Sites w),
    runSite (pure true) (sVESeg14Sites w),
    runSite (pure true) (sVESeg15Sites w),
    runSite (pure true) (sVESeg16Sites w),
    runSite (pure true) (sVESeg17Sites real w),
    runSite (pure true) (sVESeg18Sites w),
    runSite (pure true) (sVESeg19Sites w),
    runSite (pure true) (sVESeg20Sites w),
    runSite (pure true) (sVESeg21Sites w),
    runSite (pure true) (sVESeg22Sites w),
    runSite (pure true) (sVESeg23Sites w),
    runSite (pure true) (sVESeg24Sites w),
    runSite (pure true) (sVESeg25Sites w),
    runSite (pure true) (sVESeg26Sites w),
    runSite (pure true) (sVESeg27Sites w)]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
