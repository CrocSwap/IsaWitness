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
  ArmFull.Functions.ERRSELR_EL1_SysRegRead_8615029c42903774,
  ArmFull.Functions.ERXPFGF_EL1_SysRegRead_d0bdc4688b970c59,
  ArmFull.Functions.ERXPFGCDN_EL1_SysRegRead_6e5dee0a1557f09c,
  ArmFull.Functions.ERRIDR_EL1_SysRegRead_1405fcd9adc2c3a9,
  ArmFull.Functions.ERXMISC0_EL1_SysRegRead_9ea301ebf74aba67,
  ArmFull.Functions.ERXADDR_EL1_SysRegRead_e08903d0b9a89a31,
  ArmFull.Functions.PMBIDR_EL1_SysRegRead_48dfa0662916d0ce,
  ArmFull.Functions.PMSIDR_EL1_SysRegRead_51ea9fe85c485c1f,
  ArmFull.Functions.PMSCR_EL2_SysRegRead_7e9c76511198b62b,
  ArmFull.Functions.PMSFCR_EL1_SysRegRead_6babf00bd8f977b2,
  ArmFull.Functions.AMCGCR_EL0_SysRegRead_06267c37ea5fd2cb,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b184c6ea62674df7,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_50f740f5417b3e8c,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_04bf025f6505940b,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b5481b68c98a55a0,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b19d7fec0ca1e05a,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_4a0a6a309cab0296,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_c8256ab91500d7f3,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_a53d76115c4ce8dd,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_d44d986d5aa5ac28,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_02ccdb3991a6241f,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_c06031c8baa68012,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_4517fc1a9af5a349,
  ArmFull.Functions.AMCG1IDR_EL0_SysRegRead_0dbcfa52be452f1c,
  ArmFull.Functions.AMUSERENR_EL0_SysRegRead_72607d8d9c634200,
  ArmFull.Functions.AMCFGR_EL0_SysRegRead_ec6dd3c706fcda64,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_d036784f50549cc8,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_cc9416b67c23e421,
  ArmFull.Functions.AMCNTENCLR1_EL0_SysRegRead_4cb38b40de21160e,
  ArmFull.Functions.AMCNTENSET1_EL0_SysRegRead_d259e0efa9006177,
  ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_109f5242c6f95a4b,
  ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_141bbfd1d5e601d1
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
