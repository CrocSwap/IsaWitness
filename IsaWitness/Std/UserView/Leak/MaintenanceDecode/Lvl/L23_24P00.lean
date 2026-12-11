/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Lvl.L17_22P00
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure
#maint_decode_names IsaWitness.Std.Leak.MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto [
  ArmFull.Functions.AArch64_TakeException,
  ArmFull.Functions.AArch32_EnterMode,
  ArmFull.Functions.AArch32_EnterHypMode,
  ArmFull.Functions.AArch32_EnterMonitorMode,
  ArmFull.Functions.AArch64_CheckDebug,
  ArmFull.Functions.AArch64_S2Walk,
  ArmFull.Functions.AArch32_S2Walk,
  ArmFull.Functions.AArch64_ExceptionReturn,
  ArmFull.Functions.AArch64_BranchTargetException,
  ArmFull.Functions.SMEAccessTrap,
  ArmFull.Functions.AArch64_AdvSIMDFPAccessTrap,
  ArmFull.Functions.AArch64_FPTrappedException,
  ArmFull.Functions.AArch32_TakeUndefInstrException__1,
  ArmFull.Functions.TrapPACUse,
  ArmFull.Functions.AArch64_PACFailException,
  ArmFull.Functions.AArch64_DataAbort,
  ArmFull.Functions.AArch64_InstructionAbort,
  ArmFull.Functions.TakeGPCException,
  ArmFull.Functions.AArch64_WatchpointException,
  ArmFull.Functions.AArch64_BreakpointException,
  ArmFull.Functions.AArch64_VectorCatchException,
  ArmFull.Functions.AArch32_TakeDataAbortException,
  ArmFull.Functions.AArch32_TakePrefetchAbortException,
  ArmFull.Functions.AArch64_RaiseTagCheckFault,
  ArmFull.Functions.AArch64_S2Translate,
  ArmFull.Functions.AArch64_SPAlignmentFault,
  ArmFull.Functions.LDST64BTrap,
  ArmFull.Functions.MismatchedMemSetException,
  ArmFull.Functions.GCSSTRTrapException,
  ArmFull.Functions.MismatchedMemCpyException,
  ArmFull.Functions.AArch64_WFxTrap,
  ArmFull.Functions.TransactionStartTrap,
  ArmFull.Functions.AArch64_SystemAccessTrap,
  ArmFull.Functions.EXLOCKException,
  ArmFull.Functions.GCSDataCheckException,
  ArmFull.Functions.AArch64_CallSupervisor,
  ArmFull.Functions.AArch64_CheckForSVCTrap,
  ArmFull.Functions.AArch64_CallSecureMonitor,
  ArmFull.Functions.AArch64_CheckForSMCUndefOrTrap,
  ArmFull.Functions.AArch64_CallHypervisor,
  ArmFull.Functions.AArch64_CheckForERetTrap,
  ArmFull.Functions.AArch64_TakePhysicalSErrorException,
  ArmFull.Functions.AArch64_TakePhysicalIRQException,
  ArmFull.Functions.AArch64_TakePhysicalFIQException,
  ArmFull.Functions.AArch64_TakeVirtualSErrorException,
  ArmFull.Functions.AArch64_TakeVirtualIRQException,
  ArmFull.Functions.AArch64_TakeVirtualFIQException,
  ArmFull.Functions.AArch64_SoftwareBreakpoint,
  ArmFull.Functions.SVEAccessTrap
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
