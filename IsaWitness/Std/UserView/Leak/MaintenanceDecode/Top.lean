/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Lvl.L38_42P00
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.PlanNamesHb
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
/-! # Top of the maintenance-free A64 decode cone (decision 129)

Publicly re-exports every level module (each imports the whole previous stage) and proves the six cone functions
that exceed `Plan`'s fixed heartbeat budget (`InitFeatureImpl`, `TakeReset`, `AArch64_SysRegWrite` and the MSR/MRS
system-register decode and execute), with an explicit 6.4M budget. Importers use this module where they used `Part05`. -/

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure
#maint_decode_names_hb 6400000 IsaWitness.Std.Leak.MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto [
  ArmFull.Functions.InitFeatureImpl,
  ArmFull.Functions.AArch64_SysRegWrite,
  ArmFull.Functions.TakeReset,
  ArmFull.Functions.execute_aarch64_instrs_system_register_system,
  ArmFull.Functions.decode_msr_reg_aarch64_instrs_system_register_system,
  ArmFull.Functions.decode_mrs_aarch64_instrs_system_register_system
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
