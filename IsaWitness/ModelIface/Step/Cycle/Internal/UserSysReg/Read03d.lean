/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read03d
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_c0cff22e18b46a65
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_c2de0f8c4622eee8
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_e24de41e0c3b53d0
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_e7a481429e83f45a
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_ec65f2c5c1f0aa41
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_eff783e04019e7d0
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_fa3705a120ccce47
#sysreg_proj_gt ArmFull.Functions.SVCR_SysRegRead_bfac8039b65bb2b5

end IsaWitness.ModelIface.Step.SysReg.Projected.Read03d
end
