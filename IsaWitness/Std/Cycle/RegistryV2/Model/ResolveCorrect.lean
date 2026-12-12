/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Resolve
public import IsaWitness.Std.Cycle.RegistryV2.Model.Dispatch
public import IsaWitness.Std.Cycle.RegistryV2.Model.Reserved
public import IsaWitness.Std.Cycle.RegistryV2.Model.ImmFirst
public import IsaWitness.Std.Cycle.RegistryV2.Model.BranchExcSysFirst
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcRegFirst
public import IsaWitness.Std.Cycle.RegistryV2.Model.LoadStoreCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.DataProcFPSIMDCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.SMECorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.SVECorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem resolve_correct (real : Type) [SailReal real] (pc : Int) (w : BitVec 32) (g : Group) :
    dispatch real pc w g = resolve real w g := by
  cases g with
  | reserved => exact funext (reserved pc w)
  | sme => exact sme_correct real pc w
  | unallocated1 => rfl
  | sve => exact sve_correct real pc w
  | unallocated2 => rfl
  | dataProcImm => exact funext (imm_first pc w)
  | branchExcSys => exact funext (branchExcSys_first pc w)
  | loadStore => exact loadStore_correct pc w
  | dataProcReg => exact funext (dataProcReg_first real pc w)
  | dataProcFPSIMD => exact fpSimd_correct real pc w

end
end IsaWitness.Std.Cycle.RegistryV2.Model
