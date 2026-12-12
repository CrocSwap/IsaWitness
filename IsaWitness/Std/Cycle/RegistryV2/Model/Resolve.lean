/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Group
public import IsaWitness.Std.Cycle.RegistryV2.Model.ReservedHit
public import IsaWitness.Std.Cycle.RegistryV2.Model.ReservedAction
public import IsaWitness.Std.Cycle.RegistryV2.Model.ImmSites
public import IsaWitness.Std.Cycle.RegistryV2.Model.BranchExcSysSites
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcRegSites
public import IsaWitness.Std.Cycle.RegistryV2.Model.LoadStoreRun
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDRun
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMERun
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVERun

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- A complete word partition. Each segment consults the entering SEE and
selects its first enabled body. Misses reach the exact ordered terminal. -/
def resolve (real : Type) [SailReal real] (w : BitVec 32) : Group → SailM Unit
  | .reserved => fun s =>
    if reservedHit w (Register.SEE.get s.regs) then reservedAction w s else terminal s
  | .sme => smeRun real w
  | .unallocated1 => terminal
  | .sve => sveRun real w
  | .unallocated2 => terminal
  | .dataProcImm => runSite terminal (immSites w)
  | .branchExcSys => runSite terminal (branchExcSysSites w)
  | .loadStore => loadStoreRun w
  | .dataProcReg => runSite terminal (dataProcRegSites real w)
  | .dataProcFPSIMD => fpSimdRun real w

end
end IsaWitness.Std.Cycle.RegistryV2.Model
