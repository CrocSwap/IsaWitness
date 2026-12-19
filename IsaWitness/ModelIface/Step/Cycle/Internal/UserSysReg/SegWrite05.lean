/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.DbgUndef
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Write05
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite12
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite16

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite05
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segWrite05_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegWrite__seg5 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg5
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.LOREA_EL1_SysRegWrite_12823f1415052a0d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTV_TVAL_EL0_SysRegWrite_1d3b2670e7bc3a02_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.APDBKeyLo_EL1_SysRegWrite_e5f3a17864e0bd24_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGCLAIMCLR_EL1_SysRegWrite_9e17f03f8d2d5748_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_29714f88a060e4b6_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_852dfd64d8177f24_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_55cdacc69a298806_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_d9115397654925c1_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact DbgUndef.DBGBVR_EL1_SysRegWrite_fd95b8925256c672_gt ex.hd el op0 op1 CRn op2 CRm t
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_f3a1e531b8f544ee_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_5c185ce0c31c928c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_e3e0a8c119a9f320_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_91254f0a6285bce0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_c2a564a92621de17_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_7c615d5af77d3ffb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_0e74b22895679043_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_9a9c86f74847526f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_1e44505a2360dca7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_11bcd12fdb930549_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_fdd8c8e27256c2b3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_23079da74592c125_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_4c12a1266354ed31_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_c31d1fb9ddb2a17a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_b09d023fdf3ab695_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_1fb1fea2e690a0e3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PIRE0_EL1_SysRegWrite_40d0f1452720482a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AFSR0_EL2_SysRegWrite_1b5a40d7cb8265ce_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMAIR2_EL1_SysRegWrite_15a11ef20a82181c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SPMACCESSR_EL3_SysRegWrite_01596d02a5af2d0d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.CNTHV_CTL_EL2_SysRegWrite_33f75e4b41646088_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL3_SysRegWrite_8b6f2f3c0ab9da70_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL1_SysRegWrite_28a1dc91762b9c5d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL1_SysRegWrite_8900d1c129d0830f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.ZCR_EL2_SysRegWrite_bd0a9b879ec59921_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL3_SysRegWrite_f161cc4d183ca3de_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL1_SysRegWrite_8e1c739345d9c5c4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL1_SysRegWrite_2f584a7beafe4537_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.SMCR_EL2_SysRegWrite_89c07e726ee82646_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM6_EL2_SysRegWrite_f9f217fcedaa8488_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM5_EL2_SysRegWrite_6fb2fa1ed08eede5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMHCR_EL2_SysRegWrite_f33f1b3939841d4d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM7_EL2_SysRegWrite_4cef9a0deb73daae_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM2_EL2_SysRegWrite_50b38ada04e4d75f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM2_EL2_SysRegWrite_00c9bb10273a16c2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM0_EL2_SysRegWrite_207148c31e856fe4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.MPAM3_EL3_SysRegWrite_350da3ad09fd23ed_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM0_EL1_SysRegWrite_20837bf9c61cd88e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMSM_EL1_SysRegWrite_2a763b1f04834a78_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAM1_EL1_SysRegWrite_6fc49ea36a62b2f9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.MPAMVPMV_EL2_SysRegWrite_b8922db9c7895ed5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL3_SysRegWrite_f3f90e5ae77101da_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSRE0_EL1_SysRegWrite_c83d8537b51ba0c0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL2_SysRegWrite_0de052c6a803cdd2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL2_SysRegWrite_e50f9758a2aeae18_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TFSR_EL1_SysRegWrite_ff5023e822575c45_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.RGSR_EL1_SysRegWrite_bd35adfccbaf05b5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCR_EL1_SysRegWrite_f456e3e42b53d94b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.TCO_SysRegWrite_ad1525aaa3fbe60d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Write05.AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite05
