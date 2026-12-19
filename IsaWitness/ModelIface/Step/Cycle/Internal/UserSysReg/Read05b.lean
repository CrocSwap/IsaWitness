/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read05b
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.ID_DFR1_EL1_SysRegRead_de4a2c9fc10617db
#sysreg_proj_gt ArmFull.Functions.ID_ISAR5_EL1_SysRegRead_7b34ff950445f0bc
#sysreg_proj_gt ArmFull.Functions.ID_MMFR3_EL1_SysRegRead_a9cd04d27834c148
#sysreg_proj_gt ArmFull.Functions.ID_PFR1_EL1_SysRegRead_0333fe2887e1adfd
#sysreg_proj_gt ArmFull.Functions.MVFR2_EL1_SysRegRead_56cfaa06768c8d8a
#sysreg_proj_gt ArmFull.Functions.PMCNTENCLR_EL0_SysRegRead_9c63b37a1be89728
set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem PMCR_EL0_SysRegRead_e26571c3d63ff1ee_gt
    {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E
      (ArmFull.Functions.PMCR_EL0_SysRegRead_e26571c3d63ff1ee
        el op0 op1 crn op2 crm t) := by
  unfold PMCR_EL0_SysRegRead_e26571c3d63ff1ee
  unfold __get_PMCR_EL0
  unfold __IMPDEF_boolean
  unfold ImpDefBool
  sysreg_proj_gt

#sysreg_proj_gt ArmFull.Functions.PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97

end IsaWitness.ModelIface.Step.SysReg.Projected.Read05b
