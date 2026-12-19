/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.DbgUndef
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite04
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite16

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite01
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

theorem segWrite01_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg1
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GPTBR_EL3_SysRegWrite_6f7a8066a1cb6176_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHV_CVAL_EL2_SysRegWrite_a0eabf75b26da37c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_ffc42f78aa082453_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_ded364def59ffa88_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_1e501456d6155d4d_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBCR_EL1_SysRegWrite_6dec972069cd8973_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMCCFILTR_EL0_SysRegWrite_458a865c1359047a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGCLAIMSET_EL1_SysRegWrite_ebe44f0b96496255_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_SRE_EL1_SysRegWrite_b4fd95205f21b2e7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PM_SysRegWrite_b080c52627d6ad22_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegWrite_78fe7c56d4742066_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CONTEXTIDR_EL1_SysRegWrite_dd8dc6c6937913e2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TPIDR_EL1_SysRegWrite_be51f1ab4eeaabd3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTVOFF_EL2_SysRegWrite_926108484bd738bb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMUACR_EL1_SysRegWrite_5979643cbbbcd74b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.DSPSR_EL0_SysRegWrite_2829d14e4c67df55_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACTLR_EL1_SysRegWrite_7b28af04d67b98b9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.RMR_EL2_SysRegWrite_fb0b01388c042301_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VNCR_EL2_SysRegWrite_4acc113d8c83cbf3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMINTENCLR_EL1_SysRegWrite_8264587bba34a8f7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMSELR_EL0_SysRegWrite_e127f02e29e8e39d_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.DAIF_SysRegWrite_523f21b562245414_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTP_CTL_EL0_SysRegWrite_6000d5c756b25763_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_9af53f393498a306_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_09863871a70add8c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_984883ae00534017_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite01
