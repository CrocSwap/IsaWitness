/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Read09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead09
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead10
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead11
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead12
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead13
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedRead16

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegRead09
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segRead09_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31)
    (hUnalloc : GT W sX E
      (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm true t)) :
    GT W sX E (AArch64_AutoGen_SysRegRead__seg9 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg9
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1ffd06111e3a6e95_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0b650e0ab6d1b44c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1c94f14d1fd6245f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_3ce62e599c7c836c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_42de11a512022e40_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6a646a8b097b9662_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_442e3527ac440384_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5b4b28442256ea43_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_cf9b7af02d181adc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_52d32e2fdd778cdd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_843d617412783cba_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_97cc6af3e6810121_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6c5c1f71c6436b80_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_867cb054c07cff2f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_e1966593749d3d3f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0343a6528d6efd4c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_7c36b32dfd995b27_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_4a79da6f3039aa0b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_a985e159abb6644f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_54e43d4416534fcb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5dedf70f29c9772d_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_612f81995305025e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRC_EL1_SysRegRead_995cc54bcb3d899c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBSRCINJ_EL1_SysRegRead_f235ffd98eed1805_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBTS_EL1_SysRegRead_a92810602a111e63_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBFCR_EL1_SysRegRead_6dce71f1750cf1d1_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBINFINJ_EL1_SysRegRead_7c147e54f4ecbf52_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBCR_EL1_SysRegRead_e8e220b931609fe8_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBIDR0_EL1_SysRegRead_4134441fa4c3f5c2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.BRBTGTINJ_EL1_SysRegRead_0e58e4379b298df5_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSPR_EL3_SysRegRead_3f6b8f8e31fb3882_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSPR_EL1_SysRegRead_efbe68095a628d64_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSPR_EL1_SysRegRead_474789c62224c972_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCR_EL3_SysRegRead_f722c361b12a49bd_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCR_EL1_SysRegRead_c10918a3ea4a2f5c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCR_EL1_SysRegRead_a1c1abc2b55fb304_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSPR_EL2_SysRegRead_9daadab9c1c453f3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCR_EL2_SysRegRead_cc7b26a3631eab6f_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCRE0_EL1_SysRegRead_0250ee8c94b04721_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact Read09.GCSPR_EL0_SysRegRead_eb4ca18a2cca83d6_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PAR_EL1_SysRegRead_8d8d0b85bc9f516c_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.RCWSMASK_EL1_SysRegRead_431036cb88e83e2a_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR1_EL1_SysRegRead_004ea76932891707_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR1_EL1_SysRegRead_b7baefd515331ebe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL2_SysRegRead_46a02b83889584ea_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL2_SysRegRead_213283d6df4659a2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VTTBR_EL2_SysRegRead_1816600c5e2db377_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL1_SysRegRead_ea81bf619338bdf3_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact Read09.S3_op1_Cn_Cm_op2_SysRegRead_9e206a297d1c5480_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.RCWMASK_EL1_SysRegRead_5e28ff06021a9b89_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR1_EL2_SysRegRead_0c064c5f1843df74_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact hUnalloc

end IsaWitness.ModelIface.Step.SysReg.Projected.SegRead09
