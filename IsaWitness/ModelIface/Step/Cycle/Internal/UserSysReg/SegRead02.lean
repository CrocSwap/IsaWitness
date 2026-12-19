/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read02a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read02b
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead05
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead06
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead17
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead19

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead02
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead02_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg2 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg2
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGCLAIMSET_EL1_SysRegRead_e478959c32681458_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMCGCR_EL1_SysRegRead_529e10a6261e7d96_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMCGCR_EL1_SysRegRead_529e10a6261e7d96_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICC_SRE_EL1_SysRegRead_66e16dcbec736265_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PM_SysRegRead_801ea1615b4051f7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegRead_59f0de8946000971_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_AP0R_EL2_SysRegRead_5c5dde09d918dae7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CONTEXTIDR_EL1_SysRegRead_c6da578db1984530_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TPIDR_EL1_SysRegRead_cb207f415778832f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTVOFF_EL2_SysRegRead_f84a995c7f5f427c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.ID_ISAR1_EL1_SysRegRead_659998c6404a0adc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMUACR_EL1_SysRegRead_ce94146f70da9e11_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.DSPSR_EL0_SysRegRead_e92e924519c42368_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ACTLR_EL1_SysRegRead_cc5a0755f0205a72_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.RMR_EL2_SysRegRead_0cc9a425a7ab6f44_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VNCR_EL2_SysRegRead_fd49e25478d53eb1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMSELR_EL0_SysRegRead_597778422a5e1e61_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_CTLR_EL1_SysRegRead_eb1de12df33d5c37_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_d0361acb26713433_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_d72b4e2f828258be_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_433638c7dd5d7f8c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_4309271c5c3f50c2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_a505a5c15b00753c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_51af2efaff004e74_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_b92ce31d6b189d89_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_811ad3f997f59858_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_c26a621e717d6ec0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_becf2c3488c0840f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_310eb78ca3ffcdd5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_dc68673c986189cc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_0f60cc3cb4a8e9b3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_3c202af9a88305f9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_53e34bafcb1745bf_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMEVFILT2R_EL0_SysRegRead_5f57fc70d1c81668_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegRead_6535748ba14d930e_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegRead_5a702399a390f8ec_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegRead_39371d4468952849_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_rme (fun s hs hr =>
      SystemEl0Undefined.ICC_AP1R_EL1_SysRegRead_a0d3f3e1a65fa7f7_el0
        el op0 op1 CRn op2 CRm t s hs hr)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.DAIF_SysRegRead_102c97f1f2780854_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTP_CTL_EL0_SysRegRead_15357e2547a6f65f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_53822901bce95688_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_1182d540f254acac_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_0593376102dfa06d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_10f19f05478e0298_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_3152dcccddae7402_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HFGITR2_EL2_SysRegRead_9589905774d1f5d8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHV_TVAL_EL2_SysRegRead_42829873ebd7042d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_irq_SysRegRead_3f8614ad01700094_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02b.SPMOVSSET_EL0_SysRegRead_5f97da0caf1e7976_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ICH_MISR_EL2_SysRegRead_c4aa5214cb9e1506_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHP_CVAL_EL2_SysRegRead_5a841847b0720163_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read02a.CNTHP_CVAL_EL2_SysRegRead_ed1c928371f03392_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CSSELR_EL1_SysRegRead_5913225fc951e4d2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PFAR_EL2_SysRegRead_b491a80fcabf31ea_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MFAR_EL3_SysRegRead_6520d659502d749b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL2_SysRegRead_f8dd5a5a3ce06a92_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPSR_EL2_SysRegRead_c62428913c72a08e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL1_SysRegRead_906af64cf526e3f6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TCR_EL1_SysRegRead_3c972cf7b788a8a1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SCTLR2_EL1_SysRegRead_e0ec1b448b49d808_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead02
