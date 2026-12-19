/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read07c
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_55e8473fc6bbc0d9
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_7638ccb047de09f8
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_8db93fe7c2515bf5
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_bad34f14bd2fb39c
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_be6aed1af9b22a58
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_bf47e913d26baa8e
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_ca529b74c1d7516d

end IsaWitness.ModelIface.Step.SysReg.Projected.Read07c
