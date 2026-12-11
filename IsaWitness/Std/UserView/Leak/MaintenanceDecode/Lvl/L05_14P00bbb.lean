/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Lvl.L02_04P00a
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Lvl.L02_04P00b
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure
#maint_decode_names IsaWitness.Std.Leak.MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto [
  ArmFull.Functions.ESR_set__1,
  ArmFull.Functions.AArch64_vESBOperation,
  ArmFull.Functions.AArch32_PhysicalSErrorSyndrome,
  ArmFull.Functions.ZAvector_set,
  ArmFull.Functions.ZAvector_read,
  ArmFull.Functions.V_set,
  ArmFull.Functions.FFR_set,
  ArmFull.Functions.P_set,
  ArmFull.Functions.Z_set,
  ArmFull.Functions.IsFPEnabled,
  ArmFull.Functions.PMUEvent__1,
  ArmFull.Functions.SPEBranch,
  ArmFull.Functions.AArch64_BranchAddr,
  ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts,
  ArmFull.Functions.AArch32_EnterModeInDebugState,
  ArmFull.Functions.AArch64_S1TTWParamsEL10,
  ArmFull.Functions.AArch64_AddressWithAllocationTag,
  ArmFull.Functions.AArch32_EnterMonitorModeInDebugState,
  ArmFull.Functions.SPESampleLoadStore,
  ArmFull.Functions.BigEndian,
  ArmFull.Functions.GenMPAMcurEL,
  ArmFull.Functions.C27bReservedBP32,
  ArmFull.Functions.IsBreakpointEnabled,
  ArmFull.Functions.IsWatchpointEnabled,
  ArmFull.Functions.AArch64_S1CheckPermissions,
  ArmFull.Functions.AArch64_S1NextWalkStateLeaf,
  ArmFull.Functions.AArch64_S1TTBR,
  ArmFull.Functions.AArch64_TLBContextEL10,
  ArmFull.Functions.AArch64_UnalignedAccessFaults,
  ArmFull.Functions.AArch64_AccessIsTagChecked,
  ArmFull.Functions.RCWCheck,
  ArmFull.Functions.PC_read__1,
  ArmFull.Functions.FFR_read,
  ArmFull.Functions.P_read,
  ArmFull.Functions.Z_read,
  ArmFull.Functions.ASID_read,
  ArmFull.Functions.AArch64_EncodePAR,
  ArmFull.Functions.AArch32_GetS1TLBContext,
  ArmFull.Functions.AArch32_S1DisabledOutput,
  ArmFull.Functions.MAIR0_read,
  ArmFull.Functions.MAIR1_read,
  ArmFull.Functions.BTypeCompatible_PACIXSP,
  ArmFull.Functions.AArch32_ResetGeneralRegisters,
  ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg5,
  ArmFull.Functions.SPEISB,
  ArmFull.Functions.SetPSTATEFromPSR__1,
  ArmFull.Functions.LR_write,
  ArmFull.Functions.AArch64_PendingUnmaskedVirtualInterrupts,
  ArmFull.Functions.AArch64_ESBOperation,
  ArmFull.Functions.ElemFFR_set,
  ArmFull.Functions.EncodePredCount,
  ArmFull.Functions.CounterToPredicate,
  ArmFull.Functions.DecodePredCount,
  ArmFull.Functions.ZAhslice_set,
  ArmFull.Functions.ZAhslice_read
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
