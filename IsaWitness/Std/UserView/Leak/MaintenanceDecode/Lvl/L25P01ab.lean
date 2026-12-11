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
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_22af59188966bea5,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c,
  ArmFull.Functions.PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1,
  ArmFull.Functions.SCXTNUM_EL2_SysRegWrite_79fa24deaac0a4f5,
  ArmFull.Functions.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_1c79cf637de59bc4,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_f25a750222e0315f,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_5874322f7df6e594,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_3d5a9e41f298edee,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_6b9bd001fa5472bf,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_2c96fce13ad4bca3,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_9a01e4eef27687e1,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_18462f760618e8fe,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_bbc38f4d76601b93,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_26c799c330f26506,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_8596ad7b1510b4d0,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_99531412fe248a70,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_3fb61300ed3d0b2e,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_b844eaa7818871c4,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_3550aa3a97d9acb5,
  ArmFull.Functions.DBGWCR_EL1_SysRegWrite_0d601db72f451078
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
