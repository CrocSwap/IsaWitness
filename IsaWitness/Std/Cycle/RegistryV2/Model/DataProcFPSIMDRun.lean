/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunSite
public import IsaWitness.Std.Cycle.RegistryV2.Model.Terminal
public import IsaWitness.Std.Cycle.RegistryV2.Model.Chain
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg0Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg1Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg2Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg3Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg4Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg5Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg6Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg7Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg8Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg9Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg10Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg11Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg12Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg13Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg14Sites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDSeg15Sites

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

def fpSimdRun (real : Type) [SailReal real] (w : BitVec 32) : SailM Unit :=
  chain (runSite terminal (dataProcFPSIMDSeg15Sites w)) [
    runSite (pure true) (dataProcFPSIMDSeg0Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg1Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg2Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg3Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg4Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg5Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg6Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg7Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg8Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg9Sites real w),
    runSite (pure true) (dataProcFPSIMDSeg10Sites w),
    runSite (pure true) (dataProcFPSIMDSeg11Sites w),
    runSite (pure true) (dataProcFPSIMDSeg12Sites w),
    runSite (pure true) (dataProcFPSIMDSeg13Sites w),
    runSite (pure true) (dataProcFPSIMDSeg14Sites real w)]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
