/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.DbgUndef
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read01
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead03
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead04
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead05
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead17
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead19
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead20

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead01
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead01_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg1 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg1
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_ELRSR_EL2_SysRegRead_f3283fecb3432702_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL2_SysRegRead_369573c45c9746cf_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL2_SysRegRead_025a01f041322eae_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGITR_EL2_SysRegRead_2ac6d936359d43d5_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.FPCR_SysRegRead_48b824e8174adfc0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHVS_CTL_EL2_SysRegRead_46708ffedf6618c4_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APIAKeyLo_EL1_SysRegRead_7d4296cd57d27a5d_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL1_SysRegRead_26644746ac7f02e9_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL1_SysRegRead_c8d8e0186d23b218_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL3_SysRegRead_5f326570429f53a6_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegRead_30ea39c810423a08_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegRead_c149792475ac1b5e_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.SDER32_EL2_SysRegRead_6dbf529a9fc6ce3e_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VSTCR_EL2_SysRegRead_15cf4d2aac84d328_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.RVBAR_EL3_SysRegRead_d57b9abefb0ea569_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_7d149b7cd797530b_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_e9a366e0017307cb_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_4a27b429d70fb026_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_59a2849f7eb3b332_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_0219fbdb2658ca68_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_4c97fc2d1ca8cf1e_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_82c544942be55f96_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_9541923a3ae283ea_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_73e30fcdf9fe2edd_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_f925d17f40acee9c_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_fda3561b105a2867_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_c0ae6177773c98b2_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_dcb2c17a0373111a_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_69c766eb655b6bd8_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_8418bd2288f058de_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_5646c848d2870ac9_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_7000ac16a0f93cee_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_59dd9f25ebd351ac_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_3f5ceece7b1ab633_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_36f90261f51de7a4_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_bb81ca0d64a32b78_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_b5f18a055135ef08_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_384f3a84fabf1c68_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_ad118dbfadee9377_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_10cfea5393e5a113_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_ce304be785bc43da_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_d3fed862ea81087f_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_b1095a7af5788bf0_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_93e122dd4e325251_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_b7a27d9b684d8f1b_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_f8609d37ac8354cc_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMMIR_EL1_SysRegRead_0052425c6ad862e6_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICV_IAR0_EL1_SysRegRead_8bcb4b4c3394a634_el0 el op0 op1 CRn op2 CRm t s hs
        hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_IGRPEN1_EL1_SysRegRead_91fcd06cccdfe885_el0 el op0 op1 CRn op2 CRm t s
        hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GPTBR_EL3_SysRegRead_fe0f38a8cd7c60a9_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.MDCCSR_EL0_SysRegRead_01ce581683168bc2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_8c7e069d9db6465d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_d29d0353b14cc20b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_013cb2536335679a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_56d1d9f5e0f84f06_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_b7b783651f33ef8d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_8d4f3607df002a1e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_87ded94d106ff97e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_2199824cc2c1b975_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_ca2e4c8f2660e4c2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_6a3366c40ed33a8b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_9b069b7382cb8ace_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_67458b6de4d2f083_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_2014e793fb76aa0b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_bdb381032f2d5abe_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_c542f9553bc934d3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.SPMEVFILTR_EL0_SysRegRead_2f720274e00b27d8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHV_CVAL_EL2_SysRegRead_7bb539c281c21387_el0 el op0 op1 CRn op2 CRm t s
        hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read01.CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL3_SysRegRead_b3013f97ed37beea_el0 el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_1e5042e13523fa5d_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_4aa6676517b46c9d_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_4819f7c1472ce09b_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_cdb3eeaee7600974_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_34c274725a4c52be_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_ee9d701f728184a3_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_8fd16782f7a14e94_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_351735ec7986860c_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_9b50139a1fa842ce_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegRead_3fab4f560940f3bb_gt hd el op0 op1 CRn op2 CRm t
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead01
