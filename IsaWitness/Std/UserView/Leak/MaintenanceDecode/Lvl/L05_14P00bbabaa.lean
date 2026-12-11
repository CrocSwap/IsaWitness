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
  ArmFull.Functions.AArch32_TLBContextEL10,
  ArmFull.Functions.AArch32_S1Enabled,
  ArmFull.Functions.MAIR0_NS_read,
  ArmFull.Functions.MAIR1_NS_read,
  ArmFull.Functions.SSAdvance,
  ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg2,
  ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg1
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
