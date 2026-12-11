/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Lvl.L16P00
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure
#maint_decode_names IsaWitness.Std.Leak.MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto [
  ArmFull.Functions.BranchTo,
  ArmFull.Functions.Strip,
  ArmFull.Functions.AddPAC,
  ArmFull.Functions.gic_read_ram,
  ArmFull.Functions.AArch64_BreakpointValueMatch,
  ArmFull.Functions.SPESampleMemCopy,
  ArmFull.Functions.AArch32_ResetControlRegisters,
  ArmFull.Functions.AArch64_ResetControlRegisters,
  ArmFull.Functions.BRBEISB,
  ArmFull.Functions.DRPSInstruction,
  ArmFull.Functions.execute_aarch64_instrs_system_exceptions_debug_exception,
  ArmFull.Functions.FailTransaction__1,
  ArmFull.Functions.execute_aarch64_instrs_integer_pac_strip_dp_1src,
  ArmFull.Functions.__ReadGIC,
  ArmFull.Functions.AArch64_StateMatch,
  ArmFull.Functions.execute_aarch64_instrs_branch_conditional_test,
  ArmFull.Functions.AArch32_TakeReset,
  ArmFull.Functions.AArch64_TakeReset,
  ArmFull.Functions.execute_aarch64_instrs_system_barriers_isb,
  ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_dret,
  ArmFull.Functions.execute_aarch64_instrs_branch_conditional_compare,
  ArmFull.Functions.execute_aarch64_instrs_branch_conditional_hinted,
  ArmFull.Functions.execute_aarch64_instrs_branch_conditional_cond,
  ArmFull.Functions.FailTransaction,
  ArmFull.Functions.PhysMemRead,
  ArmFull.Functions.AArch64_BreakpointMatch,
  ArmFull.Functions.AArch64_WatchpointMatch,
  ArmFull.Functions.execute_aarch64_instrs_system_tme_tcancel,
  ArmFull.Functions.Halt__1,
  ArmFull.Functions.AArch64_TakeExceptionInDebugState,
  ArmFull.Functions.GPTWalk,
  ArmFull.Functions.AArch64_CheckSystemAccess,
  ArmFull.Functions.execute_aarch64_instrs_system_barriers_dsb,
  ArmFull.Functions.Halt,
  ArmFull.Functions.GranuleProtectionCheck,
  ArmFull.Functions.execute_aarch64_instrs_system_exceptions_debug_halt,
  ArmFull.Functions.CheckExceptionCatch,
  ArmFull.Functions.AArch64_CheckBreakpoint,
  ArmFull.Functions.AArch64_CheckWatchpoint,
  ArmFull.Functions.AArch64_MemSwapTableDesc,
  ArmFull.Functions.FetchDescriptor
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
