/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read07a
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.AMCFGR_EL0_SysRegRead_ec6dd3c706fcda64
#sysreg_proj_gt ArmFull.Functions.AMCG1IDR_EL0_SysRegRead_0dbcfa52be452f1c
#sysreg_proj_gt ArmFull.Functions.AMCGCR_EL0_SysRegRead_06267c37ea5fd2cb
#sysreg_proj_gt ArmFull.Functions.AMCNTENCLR0_EL0_SysRegRead_21074600beb00df2
#sysreg_proj_gt ArmFull.Functions.AMCNTENCLR1_EL0_SysRegRead_4cb38b40de21160e
#sysreg_proj_gt ArmFull.Functions.AMCNTENSET0_EL0_SysRegRead_df359e5215fe4ea4
#sysreg_proj_gt ArmFull.Functions.AMCNTENSET1_EL0_SysRegRead_d259e0efa9006177
#sysreg_proj_gt ArmFull.Functions.AMCR_EL0_SysRegRead_fe2573ba12b8cf16

end IsaWitness.ModelIface.Step.SysReg.Projected.Read07a
