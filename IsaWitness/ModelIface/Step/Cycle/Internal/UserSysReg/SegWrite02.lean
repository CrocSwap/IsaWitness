/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite04
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite05
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite06
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite14

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite02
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

theorem segWrite02_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegWrite__seg2 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg2
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_97e51861c983d469_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_46fa59434268506b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGITR2_EL2_SysRegWrite_41576daf42281ba5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHV_TVAL_EL2_SysRegWrite_6e74ff633c511335_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_irq_SysRegWrite_ce481d2491908c8e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHP_CVAL_EL2_SysRegWrite_52ce6fca4007d2da_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CSSELR_EL1_SysRegWrite_cd9c3d82f382498a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PFAR_EL2_SysRegWrite_eb19d14238ffe508_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MFAR_EL3_SysRegWrite_036c1c3c4a295873_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL2_SysRegWrite_5e3ca78864ff5189_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL2_SysRegWrite_abd009a999e4a431_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL1_SysRegWrite_97ed30db0464410e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL1_SysRegWrite_57810e368d8276c0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL1_SysRegWrite_83a6f9f68c57ef4e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL1_SysRegWrite_42dbeb1a93efc9fe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APDAKeyLo_EL1_SysRegWrite_0e1165080dd4ea81_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.NZCV_SysRegWrite_a24ec14709a57410_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL1_SysRegWrite_57c6bddf9a2482df_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL1_SysRegWrite_358d58edce00a180_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMINTENSET_EL1_SysRegWrite_fa02a19125e05aaa_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGWTR_EL2_SysRegWrite_f913499e5a0813f2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMPRI_EL1_SysRegWrite_e2f1d7169c8f876e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMUSERENR_EL0_SysRegWrite_f23002160e944ca2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_writeOutcome ctx (fun s hs =>
      h03B.SVCR_SysRegWrite_6af153139ced98f4_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs) (ex.hel3 s hs) ht)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL2_SysRegWrite_5e16f7d77f725c0b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL2_SysRegWrite_1e7d4e25c1dcc572_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL2_SysRegWrite_d6e02923e8c9c534_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHVS_CVAL_EL2_SysRegWrite_5acd4d20ee782a13_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL3_SysRegWrite_5a24dde2d7f68746_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL1_SysRegWrite_2545adf6b767cca1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL3_SysRegWrite_1c6f9ccfd5716ce3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL2_SysRegWrite_a63eac436b30cded_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL1_SysRegWrite_68df116f8fbbefed_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_A0_EL2_SysRegWrite_c9ecd55f732bd0ad_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CPACR_EL1_SysRegWrite_c63495641b6492df_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CPACR_EL1_SysRegWrite_8a190aadf7d2b08b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL1_SysRegWrite_6a2fde2a51f9c6fc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL1_SysRegWrite_f71c6fe811b4fd71_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.FPEXC32_EL2_SysRegWrite_5a68dce0d934d834_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL2_SysRegWrite_e772542d41ef21f4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL2_SysRegWrite_947c3848493bf9b8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDSCR_EL1_SysRegWrite_77b35d79c41eeb78_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL3_SysRegWrite_77100e09b4275a77_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSel_SysRegWrite_0f30d004facde41d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_fiq_SysRegWrite_2563b670f1657883_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_P0_EL2_SysRegWrite_e612f6294b4993e5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GPCCR_EL3_SysRegWrite_34a621e690dc851f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.DLR_EL0_SysRegWrite_7614507cf751cf9d_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HDFGWTR2_EL2_SysRegWrite_e3193a6400b6a613_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR2_EL1_SysRegWrite_8d0ce9228b7cb5c8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTPOFF_EL2_SysRegWrite_daa2a43614202ee5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL1_SysRegWrite_bfb8a5c21b8a15cd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL1_SysRegWrite_be844a45265221f7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VSTTBR_EL2_SysRegWrite_313d4b469c28863c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TRFCR_EL2_SysRegWrite_20a366481946c8fe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TRFCR_EL2_SysRegWrite_75efd6fa24ddc2b7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHP_CTL_EL2_SysRegWrite_52dddcddc87d9536_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite02
