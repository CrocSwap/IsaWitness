/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite06
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite07
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite14

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite03
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]

theorem segWrite03_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (_ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegWrite__seg3 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg3
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHVS_TVAL_EL2_SysRegWrite_e71ca762af073cad_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHP_TVAL_EL2_SysRegWrite_7488d8357bdbd8b8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL2_SysRegWrite_5752c6190c2458e4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMZR_EL0_SysRegWrite_f0787cf317b2b469_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHCTL_EL2_SysRegWrite_ee82b0f294f84a10_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHCTL_EL2_SysRegWrite_c57f8627acf05dc2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSDTRRX_EL1_SysRegWrite_8dcacb00f53cccfe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PFAR_EL1_SysRegWrite_c90f2cb9855a6dbf_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PFAR_EL1_SysRegWrite_8a0314eb99395480_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL2_SysRegWrite_81edbabe253f2359_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL2_SysRegWrite_238df3b108707325_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMCR_EL0_SysRegWrite_869f53f4a7621978_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMINTENCLR_EL1_SysRegWrite_26843e073959385e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_IGRPEN1_EL3_SysRegWrite_b957139b0969fa79_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.S2PIR_EL2_SysRegWrite_137a77ca21811a8a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL1_SysRegWrite_e1a1cf3df97e5908_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LORSA_EL1_SysRegWrite_8563a4250c047bc4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_0d601db72f451078_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_3550aa3a97d9acb5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_b844eaa7818871c4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_3fb61300ed3d0b2e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_99531412fe248a70_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_8596ad7b1510b4d0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_26c799c330f26506_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_bbc38f4d76601b93_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_18462f760618e8fe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_9a01e4eef27687e1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_2c96fce13ad4bca3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_6b9bd001fa5472bf_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_3d5a9e41f298edee_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_5874322f7df6e594_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_f25a750222e0315f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_1c79cf637de59bc4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCXTNUM_EL2_SysRegWrite_79fa24deaac0a4f5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCXTNUM_EL2_SysRegWrite_a7e8bf366cb42aa8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL3_SysRegWrite_d8e4dd481971160d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_22af59188966bea5_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_73822ad328f88229_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_9ca8351299928290_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTV_CTL_EL0_SysRegWrite_18ae5268f90eea09_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMIAR_EL1_SysRegWrite_38536ba4d2786fc7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TPIDR_EL3_SysRegWrite_ea00df52cbaac80c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TRFCR_EL1_SysRegWrite_cc3bca184cf88f2f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSDTRTX_EL1_SysRegWrite_a6594f8c79e7c726_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL3_SysRegWrite_95989f8c3fc9cabc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_VMCR_EL2_SysRegWrite_dff88313df61ad5f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VPIDR_EL2_SysRegWrite_8d6e5569c8c164cb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACTLR_EL3_SysRegWrite_32865ae0e6068940_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_CTLR_EL3_SysRegWrite_032d9412ecb7b900_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL2_SysRegWrite_3de2374320961a12_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL2_SysRegWrite_4119e8051bae499e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL2_SysRegWrite_3448b91e0a445f88_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHPS_CVAL_EL2_SysRegWrite_b8b5a6dbe1e48dd1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL1_SysRegWrite_6ebf0555a014e9a6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDCR_EL3_SysRegWrite_83616ee112453f2c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL3_SysRegWrite_31ae559cd6a97a1f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL3_SysRegWrite_78fc138b1a53fb7d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_trapOrUndef ctx (fun s hs =>
      h03A.PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581_ok
        el op0 op1 CRn op2 CRm t s (ex.hwriteCtx s hs))
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_SRE_EL2_SysRegWrite_84bc0d6cdc7c9072_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTPS_CTL_EL1_SysRegWrite_22bfd6d865a619e7_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite03
