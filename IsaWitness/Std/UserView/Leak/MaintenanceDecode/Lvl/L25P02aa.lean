/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.MaintenanceDecode.Lvl.L23_24P00
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure
#maint_decode_names IsaWitness.Std.Leak.MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto [
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_09863871a70add8c,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9af53f393498a306,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c,
  ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63,
  ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414,
  ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a,
  ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12,
  ArmFull.Functions.ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181,
  ArmFull.Functions.PMSELR_EL0_SysRegWrite_e127f02e29e8e39d,
  ArmFull.Functions.PMINTENCLR_EL1_SysRegWrite_8264587bba34a8f7,
  ArmFull.Functions.RMR_EL2_SysRegWrite_fb0b01388c042301,
  ArmFull.Functions.PMUACR_EL1_SysRegWrite_5979643cbbbcd74b,
  ArmFull.Functions.TPIDR_EL1_SysRegWrite_be51f1ab4eeaabd3,
  ArmFull.Functions.ICC_SRE_EL1_SysRegWrite_b4fd95205f21b2e7,
  ArmFull.Functions.DBGCLAIMSET_EL1_SysRegWrite_ebe44f0b96496255
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
