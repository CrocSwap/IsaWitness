/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read07b
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca
        el op0 op1 crn op2 crm t) := by
  unfold AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca
  unfold AMEVCNTR0_EL0_read
  sysreg_proj_gt

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem AMEVCNTR0_EL0_SysRegRead_cc9416b67c23e421_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_cc9416b67c23e421
        el op0 op1 crn op2 crm t) := by
  unfold AMEVCNTR0_EL0_SysRegRead_cc9416b67c23e421
  unfold AMEVCNTR0_EL0_read
  sysreg_proj_gt

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem AMEVCNTR0_EL0_SysRegRead_d036784f50549cc8_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_d036784f50549cc8
        el op0 op1 crn op2 crm t) := by
  unfold AMEVCNTR0_EL0_SysRegRead_d036784f50549cc8
  unfold AMEVCNTR0_EL0_read
  sysreg_proj_gt

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767
        el op0 op1 crn op2 crm t) := by
  unfold AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767
  unfold AMEVCNTR0_EL0_read
  sysreg_proj_gt

#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_0ca7d1c44e1352f0
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_11d34f68d6780256
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_34297951a57ea0ef
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_4784c0c277b5428d

end IsaWitness.ModelIface.Step.SysReg.Projected.Read07b
