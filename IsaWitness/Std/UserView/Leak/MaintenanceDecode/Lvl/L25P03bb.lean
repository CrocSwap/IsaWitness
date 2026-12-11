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
  ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_4f032bbf168e91d3,
  ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_0cc4dde298f89021,
  ArmFull.Functions.AMCNTENCLR0_EL0_SysRegRead_21074600beb00df2,
  ArmFull.Functions.AMCNTENSET0_EL0_SysRegRead_df359e5215fe4ea4,
  ArmFull.Functions.AMCR_EL0_SysRegRead_fe2573ba12b8cf16,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_0ca7d1c44e1352f0,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_bad34f14bd2fb39c,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_4784c0c277b5428d,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_e352be1aa751f006,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_34297951a57ea0ef,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_ca529b74c1d7516d,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_bf47e913d26baa8e,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329,
  ArmFull.Functions.GCR_EL1_SysRegRead_62bd5315db9a2829,
  ArmFull.Functions.RGSR_EL1_SysRegRead_64fa1a7b4e06fd7e,
  ArmFull.Functions.TFSR_EL2_SysRegRead_c301d170f18e0e34,
  ArmFull.Functions.TFSRE0_EL1_SysRegRead_e7166fad237839bf,
  ArmFull.Functions.GMID_EL1_SysRegRead_df65333e6c977d08,
  ArmFull.Functions.MPAMSM_EL1_SysRegRead_8b218aacc540b1cb,
  ArmFull.Functions.MPAM0_EL1_SysRegRead_26602bb382f28735,
  ArmFull.Functions.MPAM2_EL2_SysRegRead_f89d395320b0f023,
  ArmFull.Functions.MPAMIDR_EL1_SysRegRead_e782b807b20cd739,
  ArmFull.Functions.ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064,
  ArmFull.Functions.SMCR_EL2_SysRegRead_c0f6766b3afb8b13,
  ArmFull.Functions.SMCR_EL3_SysRegRead_131f4d5255bb9624,
  ArmFull.Functions.ZCR_EL2_SysRegRead_e12f14b3f5451ee5,
  ArmFull.Functions.ZCR_EL3_SysRegRead_db53f2dcbaed5b3a,
  ArmFull.Functions.ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be,
  ArmFull.Functions.CNTVCT_EL0_SysRegRead_1d562372e622baf9,
  ArmFull.Functions.CNTHV_CTL_EL2_SysRegRead_fe7c25cca2e88b3f,
  ArmFull.Functions.ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005
] by
  maintenance_decode_steps
end IsaWitness.Std.Leak
end
