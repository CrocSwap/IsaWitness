/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read04d
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_74117943f83c7293
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_953a504769c668b0
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531

end IsaWitness.ModelIface.Step.SysReg.Projected.Read04d
end
