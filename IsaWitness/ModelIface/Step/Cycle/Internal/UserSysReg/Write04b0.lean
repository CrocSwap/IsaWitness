/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Write04b0
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem DBGDTR_EL0_SysRegWrite_a660c15660434176_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : IsaWitness.ModelIface.Step.SysReg.Projected.SysRegCtx W sX E)
    (htdcc : ∀ u, ExecInvW W sX u →
      _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get u.regs) = 1#1)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (_ht : 0 ≤ t ∧ t ≤ 31) :
    IsaWitness.ModelIface.Step.SysReg.Projected.GT W sX E
      (DBGDTR_EL0_SysRegWrite_a660c15660434176 el op0 op1 crn op2 crm t) := by
  unfold DBGDTR_EL0_SysRegWrite_a660c15660434176
  sysreg_proj_write_gt

#sysreg_proj_write_gt ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d
#sysreg_proj_write_gt ArmFull.Functions.PMCNTENCLR_EL0_SysRegWrite_a090684957c3346b
#sysreg_proj_write_gt ArmFull.Functions.PMCR_EL0_SysRegWrite_2f94c2f617db2cff
#sysreg_proj_write_gt ArmFull.Functions.PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem POR_EL0_SysRegWrite_ebaa371431c9b104_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : IsaWitness.ModelIface.Step.SysReg.Projected.SysRegCtx W sX E)
    (hpien : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (_ht : 0 ≤ t ∧ t ≤ 31) :
    IsaWitness.ModelIface.Step.SysReg.Projected.GT W sX E
      (POR_EL0_SysRegWrite_ebaa371431c9b104 el op0 op1 crn op2 crm t) := by
  unfold POR_EL0_SysRegWrite_ebaa371431c9b104
  sysreg_proj_write_gt

end IsaWitness.ModelIface.Step.SysReg.Projected.Write04b0
