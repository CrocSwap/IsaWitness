/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read04b
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_187174725e559008
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_1a04be91449acb40
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_1f37321b901f8989
#sysreg_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_264c590d45142978

end IsaWitness.ModelIface.Step.SysReg.Projected.Read04b
end
