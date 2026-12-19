/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read03c
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_4176d7bf912de1b6
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_63f86d87692f2f5f
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_6b1045c77e27556f
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_75ed658b96b65c13
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_833b4e297c71de6a
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_957f0f2e2a9b82fd
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_99a60c759c66512d
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_a31ff8f9d8fc694e

end IsaWitness.ModelIface.Step.SysReg.Projected.Read03c
end
