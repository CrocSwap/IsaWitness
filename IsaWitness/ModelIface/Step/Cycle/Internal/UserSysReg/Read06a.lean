/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read06a
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268
#sysreg_proj_gt ArmFull.Functions.CurrentEL_SysRegRead_94be544516d41cc8
#sysreg_proj_gt ArmFull.Functions.GMID_EL1_SysRegRead_df65333e6c977d08
#sysreg_proj_gt ArmFull.Functions.ID_AA64AFR0_EL1_SysRegRead_d690252709f00b61
#sysreg_proj_gt ArmFull.Functions.ID_AA64AFR1_EL1_SysRegRead_1072eb4f153853b5
#sysreg_proj_gt ArmFull.Functions.ID_AA64SMFR0_EL1_SysRegRead_8f4054d57f9da064
#sysreg_proj_gt ArmFull.Functions.ID_AA64ZFR0_EL1_SysRegRead_dd573310e3efc3be

end IsaWitness.ModelIface.Step.SysReg.Projected.Read06a
