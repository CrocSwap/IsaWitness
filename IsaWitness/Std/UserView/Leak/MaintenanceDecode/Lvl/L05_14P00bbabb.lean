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
  ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae,
  ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd,
  ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207,
  ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255,
  ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5,
  ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a,
  ArmFull.Functions.ICC_AP1R_EL1_SysRegRead_39371d4468952849,
  ArmFull.Functions.ICC_AP1R_EL1_SysRegRead_5a702399a390f8ec,
  ArmFull.Functions.ICC_AP1R_EL1_SysRegRead_6535748ba14d930e,
  ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_51434e4b9d244793,
  ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_c718785136d493b9,
  ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe,
  ArmFull.Functions.RestoredITBits,
  ArmFull.Functions.DebugExceptionReturnSS
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
