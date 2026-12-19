/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.DbgUndef
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read00
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read06a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read06b
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead16
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead20

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead06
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

theorem segRead06_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg6 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg6
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.HDFGWTR_EL2_SysRegRead_c6796c2a296d66f8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APGAKeyLo_EL1_SysRegRead_b90c447e3bdb3387_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APDAKeyHi_EL1_SysRegRead_6f8bf97afb0e465f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06b.PMCEID1_EL0_SysRegRead_88fe472f132d5d45_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTPS_CVAL_EL1_SysRegRead_21e9c10a0f76a1d1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTPS_TVAL_EL1_SysRegRead_748a1753bd033377_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MAIR2_EL3_SysRegRead_06e8ce86a19999af_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LOREA_EL1_SysRegRead_c69af0a70feec9d7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTV_TVAL_EL0_SysRegRead_f682815b8c52312a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APDBKeyLo_EL1_SysRegRead_d57fe909b886c0fe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMDEVARCH_EL1_SysRegRead_f379f5d64ab8b025_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGCLAIMCLR_EL1_SysRegRead_ffbb497475eb383a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_d8b7590f7c00d19c_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_c3ec1516735db5f7_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_d4c2dcc933af38a7_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_8a3cda8f4660427a_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_351ab37f466f6889_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_8c3e53570d26ce7a_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_ab88cca85ec0eca9_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_a18f410293f246c4_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_755afa7df870d9ab_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_c5088163afaa4276_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_25b8861425ee4c26_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_9deb23233bdb8631_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_a6904466fe9c7a54_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_7e4c0d4f3367d780_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_08fe9aa719e4e44c_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegRead_5ed77d081c253be3_gt hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06b.PMCEID0_EL0_SysRegRead_f2e86782f8f3f9b7_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_419765ae001a7669_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_27540f902a0177f1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_3ea4dd4eabbc6db1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_3ad260c7658f264f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_6c69a5a56e08fe81_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_bfffa222b59a2eac_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_395e92ea6cb1cbd3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_e481fcd4bbdbbbdd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_fae261a7c3341309_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_469f2550ef085d68_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_5cfc3b8e8ae8a2a4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_dd3a55e2d9bbec8f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_9cebffd3d1c8ceeb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_06f47f0db897fdec_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_695a90ac9c89a050_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegRead_19cc269e021d29f0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIRE0_EL1_SysRegRead_1431908c1f187dd9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL2_SysRegRead_acffc015481d1ac8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL1_SysRegRead_961066b22ab5b10e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06b.ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.CurrentEL_SysRegRead_94be544516d41cc8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL3_SysRegRead_04a853a73f22109c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHV_CTL_EL2_SysRegRead_fe7c25cca2e88b3f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read00.CNTVCT_EL0_SysRegRead_1d562372e622baf9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL3_SysRegRead_db53f2dcbaed5b3a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL1_SysRegRead_f79acfc1d948e192_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL1_SysRegRead_ae33ffd6ee977eba_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL2_SysRegRead_e12f14b3f5451ee5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL3_SysRegRead_131f4d5255bb9624_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL1_SysRegRead_924df8670c1f630f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL1_SysRegRead_ea88aa9e02fbf3b4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL2_SysRegRead_c0f6766b3afb8b13_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM2_EL2_SysRegRead_cd39f13f6feef099_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM6_EL2_SysRegRead_a456f2178fffbd2a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM5_EL2_SysRegRead_b3b860d951143744_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMHCR_EL2_SysRegRead_29e51a9bb9c934dc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMIDR_EL1_SysRegRead_e782b807b20cd739_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM7_EL2_SysRegRead_7f9fcda98e26326e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM2_EL2_SysRegRead_f89d395320b0f023_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM2_EL2_SysRegRead_8458d45c0c29ff85_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM1_EL2_SysRegRead_d5133d205dd80497_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM0_EL2_SysRegRead_0960f12de90321b6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM3_EL2_SysRegRead_3655c8ba5ed54616_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MPAM3_EL3_SysRegRead_2770962b9f8f46c1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM0_EL1_SysRegRead_26602bb382f28735_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMSM_EL1_SysRegRead_8b218aacc540b1cb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM4_EL2_SysRegRead_2c47261ee8f811ec_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM1_EL1_SysRegRead_85039c69dab4c388_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPMV_EL2_SysRegRead_3717c7fd58152b67_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.GMID_EL1_SysRegRead_df65333e6c977d08_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL3_SysRegRead_8cd0ca2e5d9daf2c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSRE0_EL1_SysRegRead_e7166fad237839bf_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL2_SysRegRead_c301d170f18e0e34_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL2_SysRegRead_5ac7c240abc0c535_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL1_SysRegRead_629d1d7950939eef_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.RGSR_EL1_SysRegRead_64fa1a7b4e06fd7e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCR_EL1_SysRegRead_62bd5315db9a2829_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06b.TCO_SysRegRead_fec6636824256193_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read06a.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268_gt
      ctx el op0 op1 CRn op2 CRm t ht
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead06
