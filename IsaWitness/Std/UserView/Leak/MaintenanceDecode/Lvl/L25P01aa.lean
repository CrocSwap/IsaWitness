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
  ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2,
  ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809,
  ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51,
  ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074,
  ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49,
  ArmFull.Functions.PMCR_EL0_SysRegWrite_2f94c2f617db2cff,
  ArmFull.Functions.TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0,
  ArmFull.Functions.SCXTNUM_EL0_SysRegWrite_9142402a828d0db8,
  ArmFull.Functions.MECID_A1_EL2_SysRegWrite_bc98456a1287bbce,
  ArmFull.Functions.CNTHPS_TVAL_EL2_SysRegWrite_f57d636a80644cd9,
  ArmFull.Functions.ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846,
  ArmFull.Functions.TPIDRRO_EL0_SysRegWrite_7203698352c87d5e,
  ArmFull.Functions.SPSR_und_SysRegWrite_684160009ec60b5e,
  ArmFull.Functions.ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c,
  ArmFull.Functions.TCR_EL2_SysRegWrite_6c45c215eb6ac9ec,
  ArmFull.Functions.LORC_EL1_SysRegWrite_266317162c3d113d,
  ArmFull.Functions.MAIR_EL2_SysRegWrite_c3f5f844df66ccc8,
  ArmFull.Functions.DACR32_EL2_SysRegWrite_94b89018206732e0,
  ArmFull.Functions.CNTPS_CTL_EL1_SysRegWrite_22bfd6d865a619e7,
  ArmFull.Functions.ICC_SRE_EL2_SysRegWrite_84bc0d6cdc7c9072,
  ArmFull.Functions.PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581,
  ArmFull.Functions.CNTHPS_CVAL_EL2_SysRegWrite_b8b5a6dbe1e48dd1,
  ArmFull.Functions.AMAIR_EL2_SysRegWrite_4119e8051bae499e,
  ArmFull.Functions.SCTLR_EL2_SysRegWrite_3de2374320961a12,
  ArmFull.Functions.ICC_CTLR_EL3_SysRegWrite_032d9412ecb7b900,
  ArmFull.Functions.ELR_EL3_SysRegWrite_95989f8c3fc9cabc,
  ArmFull.Functions.OSDTRTX_EL1_SysRegWrite_a6594f8c79e7c726,
  ArmFull.Functions.PMIAR_EL1_SysRegWrite_38536ba4d2786fc7,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_9ca8351299928290,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_73822ad328f88229,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
