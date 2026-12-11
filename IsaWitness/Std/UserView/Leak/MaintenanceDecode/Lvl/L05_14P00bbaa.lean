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
  ArmFull.Functions.AArch32_EnterHypModeInDebugState,
  ArmFull.Functions.IsMerging,
  ArmFull.Functions.TTBR1_EL1_read,
  ArmFull.Functions.TTBR0_EL1_read,
  ArmFull.Functions.PtrHasUpperAndLowerAddRanges,
  ArmFull.Functions.AArch64_AllocationTagAccessIsEnabled,
  ArmFull.Functions.AArch64_AbortSyndrome,
  ArmFull.Functions.AArch32_ReportDataAbort,
  ArmFull.Functions.AArch32_ReportPrefetchAbort,
  ArmFull.Functions.CollectPhysicalAddress,
  ArmFull.Functions.SPESetDataVirtualAddress,
  ArmFull.Functions.AArch64_EffectiveTCF,
  ArmFull.Functions.GenMPAMatEL,
  ArmFull.Functions.HaltOnBreakpointOrWatchpoint,
  ArmFull.Functions.AArch64_GetS2TTWParams,
  ArmFull.Functions.AArch64_S1ComputePermissions,
  ArmFull.Functions.AArch64_S1ApplyOutputPerms,
  ArmFull.Functions.AlignmentEnforced,
  ArmFull.Functions.ProtectionEnabled,
  ArmFull.Functions.R_read,
  ArmFull.Functions.PAR_EL1_read,
  ArmFull.Functions.PAR_EL1_write,
  ArmFull.Functions.AArch32_S1ICacheEnabled,
  ArmFull.Functions.AArch32_S1DCacheEnabled,
  ArmFull.Functions.AArch32_S1SDHasPermissionsFault,
  ArmFull.Functions.AArch32_OutputDomain,
  ArmFull.Functions.AArch32_RemappedTEXDecode
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
