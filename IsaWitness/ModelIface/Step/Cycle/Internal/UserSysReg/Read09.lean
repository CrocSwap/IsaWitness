/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read09
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.GCSPR_EL0_SysRegRead_eb4ca18a2cca83d6
set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem S3_op1_Cn_Cm_op2_SysRegRead_9e206a297d1c5480_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.S3_op1_Cn_Cm_op2_SysRegRead_9e206a297d1c5480
        el op0 op1 crn op2 crm t) := by
  unfold S3_op1_Cn_Cm_op2_SysRegRead_9e206a297d1c5480
  unfold AArch64_ImpDefSysRegRead
  sysreg_proj_gt


end IsaWitness.ModelIface.Step.SysReg.Projected.Read09
