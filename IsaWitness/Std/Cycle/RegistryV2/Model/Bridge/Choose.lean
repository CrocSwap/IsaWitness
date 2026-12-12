/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Winner
public import IsaWitness.Std.Cycle.RegistryV2.Model.Resolve

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace Bridge

def choose (real : Type) [SailReal real] (w : BitVec 32) (see : Int) :
    Group → Option (Int × SailM Unit)
  | .reserved => if reservedHit w see then some (1017, reservedAction w) else none
  | .unallocated1 | .unallocated2 => none
  | .loadStore => winner see (load8Sites w) [
      load0Sites w,
      load1Sites w,
      load2Sites w,
      load3Sites w,
      load4Sites w,
      load5Sites w,
      load6Sites w,
      load7Sites w]
  | .sme => winner see (sMESeg16Sites real w) [
      sMESeg0Sites w,
      sMESeg1Sites real w,
      sMESeg2Sites w,
      sMESeg3Sites w,
      sMESeg4Sites w,
      sMESeg5Sites real w,
      sMESeg6Sites real w,
      sMESeg7Sites real w,
      sMESeg8Sites real w,
      sMESeg9Sites w,
      sMESeg10Sites w,
      sMESeg11Sites w,
      sMESeg12Sites w,
      sMESeg13Sites w,
      sMESeg14Sites w,
      sMESeg15Sites real w]
  | .sve => winner see (sVESeg28Sites w) [
      sVESeg0Sites real w,
      sVESeg1Sites real w,
      sVESeg2Sites real w,
      sVESeg3Sites real w,
      sVESeg4Sites real w,
      sVESeg5Sites w,
      sVESeg6Sites w,
      sVESeg7Sites w,
      sVESeg8Sites w,
      sVESeg9Sites w,
      sVESeg10Sites real w,
      sVESeg11Sites w,
      sVESeg12Sites w,
      sVESeg13Sites w,
      sVESeg14Sites w,
      sVESeg15Sites w,
      sVESeg16Sites w,
      sVESeg17Sites real w,
      sVESeg18Sites w,
      sVESeg19Sites w,
      sVESeg20Sites w,
      sVESeg21Sites w,
      sVESeg22Sites w,
      sVESeg23Sites w,
      sVESeg24Sites w,
      sVESeg25Sites w,
      sVESeg26Sites w,
      sVESeg27Sites w]
  | .dataProcFPSIMD => winner see (dataProcFPSIMDSeg15Sites w) [
      dataProcFPSIMDSeg0Sites real w,
      dataProcFPSIMDSeg1Sites real w,
      dataProcFPSIMDSeg2Sites real w,
      dataProcFPSIMDSeg3Sites real w,
      dataProcFPSIMDSeg4Sites real w,
      dataProcFPSIMDSeg5Sites real w,
      dataProcFPSIMDSeg6Sites real w,
      dataProcFPSIMDSeg7Sites real w,
      dataProcFPSIMDSeg8Sites real w,
      dataProcFPSIMDSeg9Sites real w,
      dataProcFPSIMDSeg10Sites w,
      dataProcFPSIMDSeg11Sites w,
      dataProcFPSIMDSeg12Sites w,
      dataProcFPSIMDSeg13Sites w,
      dataProcFPSIMDSeg14Sites real w]
  | .dataProcImm => winner see (immSites w) []
  | .dataProcReg => winner see (dataProcRegSites real w) []
  | .branchExcSys => winner see (branchExcSysSites w) []

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
