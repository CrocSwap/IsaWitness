/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunSite
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal
public import IsaWitness.Std.Cycle.RegistryV2.Model.Chain
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg0Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg1Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg2Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg3Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg4Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg5Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg6Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg7Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg8Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg9Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg10Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg11Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg12Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg13Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg14Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg15Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMESeg16Sites

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

def smeRun (real : Type) [SailReal real] (w : BitVec 32) : SailM Unit :=
  chain (runSite terminal (sMESeg16Sites real w)) [
    runSite (pure true) (sMESeg0Sites w),
    runSite (pure true) (sMESeg1Sites real w),
    runSite (pure true) (sMESeg2Sites w),
    runSite (pure true) (sMESeg3Sites w),
    runSite (pure true) (sMESeg4Sites w),
    runSite (pure true) (sMESeg5Sites real w),
    runSite (pure true) (sMESeg6Sites real w),
    runSite (pure true) (sMESeg7Sites real w),
    runSite (pure true) (sMESeg8Sites real w),
    runSite (pure true) (sMESeg9Sites w),
    runSite (pure true) (sMESeg10Sites w),
    runSite (pure true) (sMESeg11Sites w),
    runSite (pure true) (sMESeg12Sites w),
    runSite (pure true) (sMESeg13Sites w),
    runSite (pure true) (sMESeg14Sites w),
    runSite (pure true) (sMESeg15Sites real w)]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
