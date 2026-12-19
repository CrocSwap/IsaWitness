/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read07a
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read07b
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read07c
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read07d
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read07e
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read07f
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead17
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead18

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead07
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead07_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    SegOK W sX E (AArch64_AutoGen_SysRegRead__seg7 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg7
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_bf47e913d26baa8e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_ca529b74c1d7516d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR1_EL0_SysRegRead_34297951a57ea0ef_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVCNTR1_EL0_SysRegRead_e352be1aa751f006_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR1_EL0_SysRegRead_4784c0c277b5428d_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_bad34f14bd2fb39c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07c.AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR1_EL0_SysRegRead_0ca7d1c44e1352f0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_32a7e4332477435d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_0efd385ac3f50aa7_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_9967025452c01cd2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_906fb8ee06808f75_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_bc26fe69d64e9fcd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_fab3ea7a2072d326_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_fa89039688bc4bb9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_9b9b8289286b389f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_8025c4d237ad3c30_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_6fb8f8a119c2917d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_90b97336851e0b89_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_9c52ba86b79d6d1b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_5616d16017b0ebad_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_e7b800151f349b69_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_48d575ae64c47181_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegRead_0058ecc12215fa39_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCR_EL0_SysRegRead_fe2573ba12b8cf16_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCNTENSET0_EL0_SysRegRead_df359e5215fe4ea4_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCNTENCLR0_EL0_SysRegRead_21074600beb00df2_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVTYPER0_EL0_SysRegRead_0cc4dde298f89021_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVTYPER0_EL0_SysRegRead_4f032bbf168e91d3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVTYPER0_EL0_SysRegRead_141bbfd1d5e601d1_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVTYPER0_EL0_SysRegRead_109f5242c6f95a4b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCNTENSET1_EL0_SysRegRead_d259e0efa9006177_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCNTENCLR1_EL0_SysRegRead_4cb38b40de21160e_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR0_EL0_SysRegRead_cc9416b67c23e421_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR0_EL0_SysRegRead_d036784f50549cc8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07b.AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCFGR_EL0_SysRegRead_ec6dd3c706fcda64_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_f1c1cecc05c57faa_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_63bf321dec6513c6_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_19a0030d7d85728c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_61ebab1c5fc330a2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_14a05140a99b1d6a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_36fd38c66709d268_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_ab60ef2f0cd65aba_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_1a9e9a20154e0542_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_20dd4c2724a8f8a0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_aba56e69378156c9_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_5d5ff9d73e486760_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_810c9c7ab8f85945_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_9ccfe31177eb70bf_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_89a7234b83ebc6eb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_42fe0c3a8ef734f0_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef_ex (fun s hs =>
      SystemEl0Undefined.AMEVCNTVOFF1_EL2_SysRegRead_bc32b16140cabb5b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMUSERENR_EL0_SysRegRead_72607d8d9c634200_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCG1IDR_EL0_SysRegRead_0dbcfa52be452f1c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_4517fc1a9af5a349_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMEVTYPER1_EL0_SysRegRead_c06031c8baa68012_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVTYPER1_EL0_SysRegRead_02ccdb3991a6241f_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMEVTYPER1_EL0_SysRegRead_d44d986d5aa5ac28_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_a53d76115c4ce8dd_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMEVTYPER1_EL0_SysRegRead_c8256ab91500d7f3_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_4a0a6a309cab0296_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMEVTYPER1_EL0_SysRegRead_b19d7fec0ca1e05a_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMEVTYPER1_EL0_SysRegRead_b5481b68c98a55a0_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07d.AMEVTYPER1_EL0_SysRegRead_04bf025f6505940b_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07e.AMEVTYPER1_EL0_SysRegRead_50f740f5417b3e8c_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07f.AMEVTYPER1_EL0_SysRegRead_b184c6ea62674df7_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact Read07a.AMCGCR_EL0_SysRegRead_06267c37ea5fd2cb_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMBPTR_EL1_SysRegRead_fecbe9ae2e92d802_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSFCR_EL1_SysRegRead_6babf00bd8f977b2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSIRR_EL1_SysRegRead_fb1e9f4098f84549_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSICR_EL1_SysRegRead_21061f53bd37d43f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSDSFR_EL1_SysRegRead_dbabfebdd50e6ad5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSEVFR_EL1_SysRegRead_609a095fd2f44185_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMBLIMITR_EL1_SysRegRead_698047bfa5d212f3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMBSR_EL1_SysRegRead_65583fd5eecf376d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSCR_EL2_SysRegRead_7e9c76511198b62b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSCR_EL2_SysRegRead_feca5252d10f1b6c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSCR_EL1_SysRegRead_feea919a1dc38dc5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSIDR_EL1_SysRegRead_51ea9fe85c485c1f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMSNEVFR_EL1_SysRegRead_be9e8b2bf9a915f4_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine seg_ite _ (seg_hit ?_) ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PMBIDR_EL1_SysRegRead_48dfa0662916d0ce_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact seg_miss

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead07
