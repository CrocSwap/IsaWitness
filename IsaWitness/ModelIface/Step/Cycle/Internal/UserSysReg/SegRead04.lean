/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read04a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read04b
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read04c
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read04d
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read04e
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead16
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead04
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead04_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg4 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg4
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL1_SysRegRead_5817d7d1bdb094d0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LORSA_EL1_SysRegRead_eff0a73c3cb651d8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.SPMOVSCLR_EL0_SysRegRead_f68ae6919a317d03_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_236e531d61e35213_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_9b436b8dcf826854_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_0d4001a88a9206f8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_b7d3a0a1687ee605_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_6ed96d96594172dd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_d6acb1282794050a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_732a44d59c35aeb3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_2c1cc2102bf556aa_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_7e97fa1e73481f2d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_74bf5d2a6cfe195c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_81a0b83ef7c202d4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_ab00b8f6b1bf63cc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_d41ce14d142d5fc9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_a0df5130cffc6ec3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_782b8628944ba11a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWCR_EL1_SysRegRead_aae6422db875ace5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCXTNUM_EL2_SysRegRead_8bf0422effd0ab20_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCXTNUM_EL2_SysRegRead_af67262612e5c00e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ESR_EL3_SysRegRead_ba1b08f3b6ea1fa7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_953a504769c668b0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_74117943f83c7293_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_187174725e559008_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_1f37321b901f8989_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_1a04be91449acb40_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_59df350d04568b64_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_264c590d45142978_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04b.PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_49df7d27e017454d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04d.PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04c.PMEVTYPER_EL0_SysRegRead_303aca4655281092_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTV_CTL_EL0_SysRegRead_23c5b36dc5cb110e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMIIDR_EL1_SysRegRead_895b44f480e2fb64_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMIAR_EL1_SysRegRead_8a45c86d25fdd6b8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TPIDR_EL3_SysRegRead_165fa3219105298e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TRFCR_EL1_SysRegRead_346a67ae7b13428d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSDTRTX_EL1_SysRegRead_9df6f1b9434b173d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL3_SysRegRead_48156757f03c05da_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_VMCR_EL2_SysRegRead_7485c707cb4a586a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VPIDR_EL2_SysRegRead_c419b4414b36ba2e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACTLR_EL3_SysRegRead_c20b5bca7bc57751_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_CTLR_EL3_SysRegRead_7a137fb26d669941_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL2_SysRegRead_e3c3d9b65d84cd42_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL2_SysRegRead_8a38edf51a31f5e0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL2_SysRegRead_e7d62050e609b077_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHPS_CVAL_EL2_SysRegRead_d2662865ff7936c3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSLSR_EL1_SysRegRead_ee8639dd7aebdefe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL1_SysRegRead_4ac11836ed369460_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDCR_EL3_SysRegRead_fa75e32e1a0e4d27_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR_EL3_SysRegRead_098fd5c15cd15cd8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL3_SysRegRead_87ae87d52be38631_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.PMCNTENSET_EL0_SysRegRead_4d90af887d9c8c94_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_SRE_EL2_SysRegRead_7b340e47907381fb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTPS_CTL_EL1_SysRegRead_b28f26339dbc713f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.DACR32_EL2_SysRegRead_7553854be98ecb11_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.CNTPCT_EL0_SysRegRead_30a0e264d583fe56_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL2_SysRegRead_c37e0065b9939c9e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LORC_EL1_SysRegRead_50b423e6e0102ba8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCXTNUM_EL1_SysRegRead_32a07f15f90850b2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL2_SysRegRead_424c76a4449d67b2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.CCSIDR2_EL1_SysRegRead_7161997c851583ee_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.CTR_EL0_SysRegRead_17103694dd49566e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_und_SysRegRead_ffbc14073ddb1072_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04a.ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read04e.SSBS_SysRegRead_2e7b32f98c2852d5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CPTR_EL3_SysRegRead_7b3995450955fa38_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.S2POR_EL1_SysRegRead_e4b7b03dbe33ccaa_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead04
