/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite00
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite01
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite03
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite15

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite00
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

theorem segWrite00_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg0
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HCR_EL2_SysRegWrite_f7613e1ff35a2f03_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VTCR_EL2_SysRegWrite_087e5f2e2721566e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HDFGRTR_EL2_SysRegWrite_3a295a56b6f65626_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_abt_SysRegWrite_fcfb847bea953cff_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_af9b8f005bb45cf2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_3b6fa0a247977dad_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_7f74a03659a9be73_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_ada04edc200eb7de_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_377d2c4427bc7a74_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_fd7b4774b600f5ba_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_3b8d5d6ae4931c55_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_d4cc97ca4abc2b38_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_1726583f5c5d911a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_899098384db50f2b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_8674efc2931dff61_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_60f29686bdc4ef5f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_3ca439f034b85455_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_ce3f5174c2a18c3b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_88b3b2552632aea7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_8e2173d5288ec9f6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDCCINT_EL1_SysRegWrite_fbfdab04982e8c96_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL2_SysRegWrite_18f30a52eaaac96f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL2_SysRegWrite_d9d23429c1d08a8f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APIBKeyHi_EL1_SysRegWrite_0d10c61af3148541_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SP_EL2_SysRegWrite_ff905d2134243823_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR2_EL2_SysRegWrite_61260f52329ef360_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR2_EL2_SysRegWrite_c04bf19f053d56ef_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL1_SysRegWrite_2d18d2815288c81b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL1_SysRegWrite_c81bcd0055a15f7e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL1_SysRegWrite_2e8be6fdfdb29f96_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL3_SysRegWrite_7cd20b115677d482_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ALLINT_SysRegWrite_28e93c037c43b390_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMECR_EL1_SysRegWrite_bfd14cc2e39e3a19_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL2_SysRegWrite_428ab6f83a3c959c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL2_SysRegWrite_9fa5a0aa6e6a37d8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMROOTCR_EL3_SysRegWrite_0baeba57352c9f52_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHPS_CTL_EL2_SysRegWrite_c59654dd3579a2a6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VMECID_A_EL2_SysRegWrite_d4d52ce2ee2e86c2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_RL_A_EL3_SysRegWrite_be910360ddec275a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HSTR_EL2_SysRegWrite_bdeca187ad74c419_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL1_SysRegWrite_544016ebf1c83382_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL1_SysRegWrite_853552cc3b84fd15_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HAFGRTR_EL2_SysRegWrite_9a7efd61edbaec8c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL3_SysRegWrite_09c8bd91786b4cc2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACCDATA_EL1_SysRegWrite_8e0ffec0877851f7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIR_EL3_SysRegWrite_159b4ed98919a7a7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSDLR_EL1_SysRegWrite_3d852917a7f252a5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL1_SysRegWrite_1f16cf8f72a09413_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PAN_SysRegWrite_2264c0f921011765_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSSCR_EL1_SysRegWrite_13422cd11e2f6998_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CONTEXTIDR_EL2_SysRegWrite_8c6e5eeae39e62ee_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CONTEXTIDR_EL2_SysRegWrite_ba4861401c41da1a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TPIDR_EL2_SysRegWrite_6e0625002baa042c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.FPSR_SysRegWrite_d0a803d1b7d0c76d_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTP_TVAL_EL0_SysRegWrite_4aac8466b90febf7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACTLR_EL2_SysRegWrite_55fae67ae0a6faf2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL2_SysRegWrite_89ae3d074e337e2e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL2_SysRegWrite_58cf9956b761a13c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGITR_EL2_SysRegWrite_11b3edecdb0dbac6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.FPCR_SysRegWrite_b4b7f4f4f63e39e4_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHVS_CTL_EL2_SysRegWrite_9787f6cf7c77decc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APIAKeyLo_EL1_SysRegWrite_19be32b7aee48c9e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL1_SysRegWrite_f6ec7d62f3c86b85_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL1_SysRegWrite_6eda6cd61ef5c926_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL3_SysRegWrite_d150ecea5bb2beb8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegWrite_20248cc458e10785_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP1R_EL2_SysRegWrite_d831d83b4ca8a5a2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_DIR_EL1_SysRegWrite_956e5112d301f88c_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.SDER32_EL2_SysRegWrite_cf03546943dc260a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VSTCR_EL2_SysRegWrite_9398e11d9c39d020_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite00
