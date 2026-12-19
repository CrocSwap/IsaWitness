/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read00
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead00
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead01
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead02
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead03
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead19

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead00
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead00_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg0 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg0
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HCR_EL2_SysRegRead_5224f361c75e16cb_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_MMFR2_EL1_SysRegRead_8d15523f6def058f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_MMFR4_EL1_SysRegRead_f8caea53c1015428_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VTCR_EL2_SysRegRead_f801b4fb3334c4c3_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HDFGRTR_EL2_SysRegRead_2c14bf21b897a1bb_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICV_NMIAR1_EL1_SysRegRead_fc1b7cc86475bbcb_el0 el op0 op1 CRn op2 CRm t s
        hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_abt_SysRegRead_ced162955bfdf7d0_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_7b87e2c873df96d3_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_c81d0fe793ef58d2_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_f0dfb1b6bea2d67b_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_acbe44db6613ec59_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_9bbb7ed062f56571_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_aea95b9712305e61_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_7b5788e0eea7d16d_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_5892cb2908346b8f_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_4e742d1e920f7e6a_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_a618297619bdffa8_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_fa3ca488734d3bcc_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_77cba5409a6a519d_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_6fc0cefa24d83ad7_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_699f2fe4ff960178_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_b2fb82f050f6bc86_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegRead_760236e55a89ef60_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDCCINT_EL1_SysRegRead_8ab11d15362084e3_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL2_SysRegRead_b9e6082fd3098e22_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL2_SysRegRead_1719ba3e87a9ae64_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_HPPIR1_EL1_SysRegRead_49e183ca83eb8361_el0 el op0 op1 CRn op2 CRm t s
        hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APIBKeyHi_EL1_SysRegRead_8d14ffa361259fa2_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SP_EL2_SysRegRead_d604bd0fb0757c08_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegRead_c718785136d493b9_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegRead_51434e4b9d244793_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegRead_c5e122be1753fb85_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMCFGR_EL1_SysRegRead_3bbfca307eea028a_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR2_EL2_SysRegRead_5dd157d2d7e53a90_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR2_EL2_SysRegRead_d12dd160e7a3b2d0_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL1_SysRegRead_00d45479b3791ebf_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL1_SysRegRead_a03e2d9d46c81b7f_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL1_SysRegRead_0503f2c5949dd1a4_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICV_BPR1_EL1_SysRegRead_3b949083543338aa_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL3_SysRegRead_0d04522059172f43_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_ISAR2_EL1_SysRegRead_b7383eed8683183b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ALLINT_SysRegRead_ee53c92ec04c7280_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMECR_EL1_SysRegRead_701363aef834edcc_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.AIDR_EL1_SysRegRead_3367279f59657745_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_PMR_EL1_SysRegRead_538510958f22076c_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.RMR_EL1_SysRegRead_9adb359c4ff7cc32_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.SPMSCR_EL1_SysRegRead_2d556bc720f0d5f6_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.PMICFILTR_EL0_SysRegRead_b736a151969b8c3c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.SPMCNTENSET_EL0_SysRegRead_d76b56a27ec0166e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.CNTVCT_EL0_SysRegRead_1d562372e622baf9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_HPPIR0_EL1_SysRegRead_03eb902d5ba703ac_el0 el op0 op1 CRn op2 CRm t s
        hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL2_SysRegRead_98b7799847de6b3f_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL2_SysRegRead_cdeb265f6e920d74_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMROOTCR_EL3_SysRegRead_cc1acadd5685fbb1_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHPS_CTL_EL2_SysRegRead_9ed12a041f4d5569_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VMECID_A_EL2_SysRegRead_aa29d8316696b535_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.RVBAR_EL2_SysRegRead_4cac2371e78214e1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_RL_A_EL3_SysRegRead_50a71cb28bab1988_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HSTR_EL2_SysRegRead_4e780f9f195cb950_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL1_SysRegRead_66ca2d8fc428dd45_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL1_SysRegRead_f6ee03bc53b980dd_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HAFGRTR_EL2_SysRegRead_b9d391a626b7035e_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL3_SysRegRead_dd4204e711df2c15_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_BPR0_EL1_SysRegRead_b8c7d452ff7b9c66_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACCDATA_EL1_SysRegRead_6deec7bc548bcc31_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIR_EL3_SysRegRead_1dc2ca24d5a22e66_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSDLR_EL1_SysRegRead_b4a733586ba54671_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL1_SysRegRead_ce1d601189e8030e_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL1_SysRegRead_043383b392ab2b8a_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PAN_SysRegRead_ffa7ce033244778f_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.REVIDR_EL1_SysRegRead_ec0a78562653e4de_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSSCR_EL1_SysRegRead_a6c1e79f31190a60_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LORID_EL1_SysRegRead_3eb3572baf1f9d7d_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CONTEXTIDR_EL2_SysRegRead_dc0e6b987e373678_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CONTEXTIDR_EL2_SysRegRead_0a5ce1fa99f54107_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TPIDR_EL2_SysRegRead_840081a307f6cade_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.FPSR_SysRegRead_f0c8f9b942affbc0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTP_TVAL_EL0_SysRegRead_65dd187dcad1babf_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.PMICNTR_EL0_SysRegRead_468ebcab1dcb0580_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACTLR_EL2_SysRegRead_949275ba7f389456_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_EISR_EL2_SysRegRead_b94071bbed7793e6_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.MIDR_EL1_SysRegRead_5aac357d91bc3b98_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_RPR_EL1_SysRegRead_ed1234736c835707_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead00
