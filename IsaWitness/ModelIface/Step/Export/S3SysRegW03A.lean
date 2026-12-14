/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5PmevcntrA
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5PmevcntrB
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5PmevtyperA
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5PmevtyperB
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5Spmevfilt2r
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5Spmevfiltr
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.Big5Spmevtyper
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.MiscTrapA
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.MiscTrapB

/-! # Export `[X]` for `ModelIface.Step.S3SysRegW.Facts03A` (132/143 Write0..3 handlers) -/

namespace IsaWitness.ModelIface.Step.Export.S3SysRegW03A
set_option autoImplicit false

public noncomputable instance [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3SysRegW.Facts03A where
  PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d_ok
  PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553_ok
  PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e_ok
  RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6_ok
  SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e_ok
  DSPSR_EL0_SysRegWrite_2829d14e4c67df55_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.DSPSR_EL0_SysRegWrite_2829d14e4c67df55_ok
  PMCCFILTR_EL0_SysRegWrite_458a865c1359047a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMCCFILTR_EL0_SysRegWrite_458a865c1359047a_ok
  PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c_ok
  PMEVCNTR_EL0_SysRegWrite_09863871a70add8c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_09863871a70add8c_ok
  PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27_ok
  PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba_ok
  PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce_ok
  PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b_ok
  PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49_ok
  PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9_ok
  PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf_ok
  PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8_ok
  PMEVCNTR_EL0_SysRegWrite_984883ae00534017_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_984883ae00534017_ok
  PMEVCNTR_EL0_SysRegWrite_9af53f393498a306_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_9af53f393498a306_ok
  PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c_ok
  PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6_ok
  PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63_ok
  PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c_ok
  PMSELR_EL0_SysRegWrite_e127f02e29e8e39d_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMSELR_EL0_SysRegWrite_e127f02e29e8e39d_ok
  RMR_EL2_SysRegWrite_fb0b01388c042301_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.RMR_EL2_SysRegWrite_fb0b01388c042301_ok
  SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3_ok
  SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3_ok
  SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597_ok
  SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403_ok
  SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448_ok
  SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9_ok
  SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4_ok
  SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567_ok
  SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12_ok
  SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e_ok
  SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a_ok
  SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1_ok
  SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f_ok
  SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4_ok
  SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4_ok
  SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb_ok
  SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d_ok
  SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad_ok
  SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407_ok
  SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75_ok
  SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331_ok
  SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee_ok
  SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c_ok
  SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f_ok
  SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd_ok
  SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a_ok
  SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51_ok
  SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1_ok
  SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308_ok
  SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94_ok
  SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798_ok
  SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6_ok
  CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32_ok
  DLR_EL0_SysRegWrite_7614507cf751cf9d_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.DLR_EL0_SysRegWrite_7614507cf751cf9d_ok
  PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3_ok
  PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908_ok
  PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b_ok
  PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a_ok
  PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26_ok
  PMEVCNTR_EL0_SysRegWrite_46fa59434268506b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_46fa59434268506b_ok
  PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75_ok
  PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f_ok
  PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b_ok
  PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4_ok
  PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87_ok
  PMEVCNTR_EL0_SysRegWrite_97e51861c983d469_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_97e51861c983d469_ok
  PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72_ok
  PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495_ok
  PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf_ok
  PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd_ok
  PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b_ok
  SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd_ok
  SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6_ok
  SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f_ok
  SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a_ok
  SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28_ok
  SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6_ok
  SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550_ok
  SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba_ok
  SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d_ok
  SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c_ok
  SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2_ok
  SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0_ok
  SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a_ok
  SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa_ok
  SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889_ok
  SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944_ok
  SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284_ok
  SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98_ok
  DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254_ok
  PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581_ok
  PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e_ok
  PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5_ok
  PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60_ok
  PMEVTYPER_EL0_SysRegWrite_22af59188966bea5_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_22af59188966bea5_ok
  PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328_ok
  PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1_ok
  PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3_ok
  PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1_ok
  PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1_ok
  PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652_ok
  PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c_ok
  PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7_ok
  PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f_ok
  PMEVTYPER_EL0_SysRegWrite_73822ad328f88229_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_73822ad328f88229_ok
  PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e_ok
  PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7_ok
  PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db_ok
  PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141_ok
  PMEVTYPER_EL0_SysRegWrite_9ca8351299928290_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_9ca8351299928290_ok
  PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b_ok
  PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b_ok
  PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2_ok
  PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd_ok
  PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98_ok
  PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152_ok
  PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575_ok
  PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6_ok
  PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2_ok
  PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3_ok
  PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad_ok
  PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f_ok
  PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a_ok
  PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b_ok
  PMZR_EL0_SysRegWrite_f0787cf317b2b469_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.PMZR_EL0_SysRegWrite_f0787cf317b2b469_ok
  SPMCR_EL0_SysRegWrite_869f53f4a7621978_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMCR_EL0_SysRegWrite_869f53f4a7621978_ok
  SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50_ok

end IsaWitness.ModelIface.Step.Export.S3SysRegW03A
