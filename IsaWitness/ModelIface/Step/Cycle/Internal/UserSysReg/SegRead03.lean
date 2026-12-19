/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read03a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read03b
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read03c
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read03d
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead06
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead07
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead08
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead19

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead03
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead03_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg3 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg3
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL1_SysRegRead_90cdeb4a4ee1955f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APDAKeyLo_EL1_SysRegRead_da997907626beb36_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ISR_EL1_SysRegRead_9452dc797f0bae53_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.NZCV_SysRegRead_66dd3f91dc048279_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL1_SysRegRead_3cf8f86fbb276328_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL1_SysRegRead_00f51d0e1b73738c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMCCNTSVR_EL1_SysRegRead_1c4e4329b1d511c2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECIDR_EL2_SysRegRead_22d6791638dc141a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_833b4e297c71de6a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_e7a481429e83f45a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_6b1045c77e27556f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_e24de41e0c3b53d0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_957f0f2e2a9b82fd_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_63f86d87692f2f5f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_c2de0f8c4622eee8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_4176d7bf912de1b6_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_fa3705a120ccce47_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.SPMEVTYPER_EL0_SysRegRead_12d4102729189c27_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_eff783e04019e7d0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_a31ff8f9d8fc694e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_99a60c759c66512d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_c0cff22e18b46a65_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SPMEVTYPER_EL0_SysRegRead_ec65f2c5c1f0aa41_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03c.SPMEVTYPER_EL0_SysRegRead_75ed658b96b65c13_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.SMIDR_EL1_SysRegRead_35f7ac0cb705482a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGWTR_EL2_SysRegRead_efd0bbb67b091b14_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMPRI_EL1_SysRegRead_ce73dae3ecbf18f6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.PMUSERENR_EL0_SysRegRead_4984184853b93fa2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03d.SVCR_SysRegRead_bfac8039b65bb2b5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL2_SysRegRead_4e11a5aa656bf495_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL2_SysRegRead_c6e17744cc03d54f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL2_SysRegRead_0f9ce6311b1205f6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHVS_CVAL_EL2_SysRegRead_e87d470dc26af07a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR_EL3_SysRegRead_6ae2b7096922ae74_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VBAR_EL1_SysRegRead_f248fbb25db37a7b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL3_SysRegRead_2d1994fbdbde12d8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.SPMCNTENCLR_EL0_SysRegRead_1114ed6fac10af30_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.RVBAR_EL1_SysRegRead_c839c12def98ebc4_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR1_EL2_SysRegRead_a12c342eb9f7885a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ELR_EL1_SysRegRead_a79af82b86a9e639_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_A0_EL2_SysRegRead_d1ae9fcf467da39c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICV_IAR1_EL1_SysRegRead_e78579ad210f1e05_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CPACR_EL1_SysRegRead_3ecedf6fe7690be4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CPACR_EL1_SysRegRead_00e702278c481e13_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.POR_EL1_SysRegRead_4e2353406e7396e0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL1_SysRegRead_563abdf3a232cd99_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.FPEXC32_EL2_SysRegRead_0bed2a86b1b2240d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL2_SysRegRead_88d9ce00117fb633_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL2_SysRegRead_64c24db4df3eb258_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDSCR_EL1_SysRegRead_cf631f2b4ddd25e0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR_EL3_SysRegRead_3a3602f6f0c9e03f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSel_SysRegRead_40cc9773567bb9cf_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_fiq_SysRegRead_efae9f97878743e3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MECID_P0_EL2_SysRegRead_63d80c0de4f28c1a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GPCCR_EL3_SysRegRead_709f878e2648a87d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.ID_PFR0_EL1_SysRegRead_51a48b3c62008265_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.PMCCNTR_EL0_SysRegRead_ec496c5d54ab7b85_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.MVFR1_EL1_SysRegRead_ac66b9abd61faeb2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.DLR_EL0_SysRegRead_635696e4f590448d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HDFGWTR2_EL2_SysRegRead_5781127e61739817_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR2_EL1_SysRegRead_c832348f3796463e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.ID_ISAR0_EL1_SysRegRead_24c5894e067c2865_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTPOFF_EL2_SysRegRead_bfece51207f46d78_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL1_SysRegRead_859cbb0383226d9f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL1_SysRegRead_58d465b1f7d8b040_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.DCZID_EL0_SysRegRead_9bb2971f34b1558f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VSTTBR_EL2_SysRegRead_5dcb8c3ead41869d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TRFCR_EL2_SysRegRead_adc3a07d7fc07643_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TRFCR_EL2_SysRegRead_3507a58ffe771821_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHP_CTL_EL2_SysRegRead_fc0ab47b2d1292cd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHVS_TVAL_EL2_SysRegRead_7b30facaa926411e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHP_TVAL_EL2_SysRegRead_ddcf2e9dd3ff2611_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL2_SysRegRead_aebb0159a0970aae_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHCTL_EL2_SysRegRead_25bfe781a33503e5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHCTL_EL2_SysRegRead_c39dc9ffb55dc488_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMICNTSVR_EL1_SysRegRead_1ebf8763b2140fc4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MDRAR_EL1_SysRegRead_9bbd6b527037e7d1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.OSDTRRX_EL1_SysRegRead_ed7388c985c3d430_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PFAR_EL1_SysRegRead_edf49fc5ee95c8c2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PFAR_EL1_SysRegRead_648f6bc41e720a7a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.IFSR32_EL2_SysRegRead_bc5173df6fb29c65_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL2_SysRegRead_49254d82e8554d12_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.FAR_EL2_SysRegRead_7a873e0d64ef42a5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03b.SPMCR_EL0_SysRegRead_8d094d8673390ddf_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMINTENCLR_EL1_SysRegRead_6d6d9e36e779f16f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_IGRPEN1_EL3_SysRegRead_36d699c35dbd8f69_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.S2PIR_EL2_SysRegRead_2ac98b74605e5456_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read03a.ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb_gt
      ctx el op0 op1 CRn op2 CRm t ht
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead03
