/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read04a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read05a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read05b
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read05c
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read05d
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read05e
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read05f
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead16
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead17
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead19

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead05
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead05_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg5 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg5
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGRTR2_EL2_SysRegRead_e34348a8454b3058_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.TPIDRRO_EL0_SysRegRead_914a0b925fac624e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTP_CVAL_EL0_SysRegRead_ea3c2820c47244b3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.RMR_EL3_SysRegRead_412ca53e076c7a6e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_HCR_EL2_SysRegRead_2d127848d9701956_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_IGRPEN0_EL1_SysRegRead_5872e0ee48947240_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHPS_TVAL_EL2_SysRegRead_893c5b3a9908faeb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_A1_EL2_SysRegRead_c4456c8d850c3339_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL1_SysRegRead_9571f6fe9c5fe082_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.SCXTNUM_EL0_SysRegRead_73b90ab9431e2a86_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.ID_AA64MMFR0_EL1_SysRegRead_52d0be9703325603_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.TPIDR2_EL0_SysRegRead_71cf61d7c1b2b93d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.PMCR_EL0_SysRegRead_e26571c3d63ff1ee_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_6629043b009838f2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_47746fabe04a4008_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.SPMEVCNTR_EL0_SysRegRead_bcfc64cd2c6760f8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.SPMEVCNTR_EL0_SysRegRead_ab354cbb8f86428d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.SPMEVCNTR_EL0_SysRegRead_dd0fbaf64169b322_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.SPMEVCNTR_EL0_SysRegRead_17c3b03e92e863c8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_3e60f4578776ee77_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.SPMEVCNTR_EL0_SysRegRead_2a5f7477440a0d8c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_3bbdde355e317836_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_9efab29059e715cc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.SPMEVCNTR_EL0_SysRegRead_d23e4db3dd4c8878_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_7ed464eec50f477f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_678889e62977a375_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.SPMEVCNTR_EL0_SysRegRead_ab17ee4b9b9152f9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05d.SPMEVCNTR_EL0_SysRegRead_2a6f6484aeebace8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.SPMEVCNTR_EL0_SysRegRead_21440ea7cf979c85_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HDFGRTR2_EL2_SysRegRead_fb9db770ba4c3bae_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGPRCR_EL1_SysRegRead_cbb37eb996d3a77c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.PMCNTENCLR_EL0_SysRegRead_9c63b37a1be89728_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SDER32_EL3_SysRegRead_e8c9baf258d1c833_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HPFAR_EL2_SysRegRead_9238fb9a3f4fb1bb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VMPIDR_EL2_SysRegRead_4d4e4e0bcb925136_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05f.VMPIDR_EL2_SysRegRead_6d0c680fdfd4837e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.ID_AA64MMFR3_EL1_SysRegRead_a84482354ffb3943_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_VTR_EL2_SysRegRead_35151b955e524a69_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDSELR_EL1_SysRegRead_793ed69a5a9eaab3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.DBGDTR_EL0_SysRegRead_59f5860954a90673_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APIAKeyHi_EL1_SysRegRead_369091161dd81da7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCXTNUM_EL3_SysRegRead_ad99c3bb5365f4d5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APGAKeyHi_EL1_SysRegRead_0a5b468704a60aab_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL3_SysRegRead_1921cc85b07f3896_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05f.TPIDR_EL0_SysRegRead_512297cd575d98fa_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.ID_AFR0_EL1_SysRegRead_8cb989b34cb8a122_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDCR_EL2_SysRegRead_b8f16b372834c035_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SP_EL1_SysRegRead_424b458c54382730_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.UAO_SysRegRead_4c61cdd9d285c8cc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIR_EL1_SysRegRead_9dc8ce566aa0dbe0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIR_EL1_SysRegRead_d6ac17cfc2f564cb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTKCTL_EL1_SysRegRead_dfa3587117fd7e6d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIR_EL2_SysRegRead_e7b38688c081b516_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.RNDRRS_SysRegRead_8cd65845e0b85be3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APIBKeyLo_EL1_SysRegRead_c29446436810902b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LORN_EL1_SysRegRead_f1da155c7f7014b9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL3_SysRegRead_df09fc431da6e372_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.CCSIDR_EL1_SysRegRead_5f1582fb2f446af0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APDBKeyHi_EL1_SysRegRead_e38d9de67a6082a7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VMECID_P_EL2_SysRegRead_85067caadb2f69e9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMPRIMAP_EL2_SysRegRead_c09b27037a76a5c0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSECCR_EL1_SysRegRead_2b476cb67a617cfe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.RNDR_SysRegRead_cb03dcf786233956_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.DBGVCR32_EL2_SysRegRead_6fe9bc763220955c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGRTR_EL2_SysRegRead_2d8c69ae2f7682c6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.ID_DFR0_EL1_SysRegRead_fd3ff6eac0bbb4f5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CPTR_EL2_SysRegRead_70f3036b7ed095c4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.CLIDR_EL1_SysRegRead_e5c2643fd321419d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTV_CVAL_EL0_SysRegRead_e31d635daf585919_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HCRX_EL2_SysRegRead_ac90b414dcf6527a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05c.POR_EL0_SysRegRead_b50bc065c1491be2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SP_EL0_SysRegRead_83d763503fa7e549_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGWTR2_EL2_SysRegRead_67317c38f0a466b6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMINTENSET_EL1_SysRegRead_93608e9ab6758704_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIRE0_EL2_SysRegRead_77b4d92b42d1e381_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIRE0_EL2_SysRegRead_9885888a54ddcb18_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_P1_EL2_SysRegRead_7875ab7fe28cd25b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HACR_EL2_SysRegRead_d6fb34f6f0d841c4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.CNTPCT_EL0_SysRegRead_30a0e264d583fe56_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.MVFR2_EL1_SysRegRead_56cfaa06768c8d8a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05e.SPMSELR_EL0_SysRegRead_423f70f41ec02ca1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL3_SysRegRead_3e5d4dd4506a8fae_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMDEVAFF_EL1_SysRegRead_14639bbf25c1b503_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05a.DIT_SysRegRead_80b5d608e76aa495_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCR_EL3_SysRegRead_b8dcdb7a98ef0967_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_SRE_EL3_SysRegRead_7a177b6c72e9cd7e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL3_SysRegRead_bbfc01f9fd46f6c4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read05b.ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148_gt
      ctx el op0 op1 CRn op2 CRm t ht
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead05
