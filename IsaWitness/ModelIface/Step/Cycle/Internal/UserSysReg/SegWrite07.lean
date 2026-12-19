/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Write07
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedWrite12

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite07
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem segWrite07_ok {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (_ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31)
    (hUnalloc : GT W sX E
      (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm false t)) :
    GT W sX E (AArch64_AutoGen_SysRegWrite__seg7 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg7
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCR_EL1_SysRegWrite_f74f83dd6c534093_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSPR_EL2_SysRegWrite_f0fb2104021e0393_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCR_EL2_SysRegWrite_69ee046b6f0cd4a2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSCRE0_EL1_SysRegWrite_23a06c4b91079e78_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.GCSPR_EL0_SysRegWrite_5641ca6b298c3087_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.PAR_EL1_SysRegWrite_0aa8c34fdfcc39e2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.RCWSMASK_EL1_SysRegWrite_ac52083fadb4f430_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR1_EL1_SysRegWrite_949dc27ace2a7dbe_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR1_EL1_SysRegWrite_4d156e352c93f29e_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL2_SysRegWrite_6f2504a3aff125cc_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL2_SysRegWrite_4eaec85b078ecd3b_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.VTTBR_EL2_SysRegWrite_e5049cda9fc04134_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR0_EL1_SysRegWrite_1418275ded3dcceb_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact Write07.S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52_gt
      ctx el op0 op1 CRn op2 CRm t ht
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.RCWMASK_EL1_SysRegWrite_41a34d24e689c9c2_el0
        el op0 op1 CRn op2 CRm t s hs)
  refine gt_ite _ ?_ ?_
  · exact gt_of_el0_undef (fun s hs =>
      SystemEl0Undefined.TTBR1_EL2_SysRegWrite_2b203badd6cd49c7_el0
        el op0 op1 CRn op2 CRm t s hs)
  exact hUnalloc

end IsaWitness.ModelIface.Step.SysReg.Projected.SegWrite07
