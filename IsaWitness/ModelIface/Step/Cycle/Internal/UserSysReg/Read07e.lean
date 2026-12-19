/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read07e
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_378b824787ad2fa8
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_4517fc1a9af5a349
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_4a0a6a309cab0296
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_50f740f5417b3e8c
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_9fc9c2c315f2eddc
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_a53d76115c4ce8dd
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_ace2a16645ca5a01

end IsaWitness.ModelIface.Step.SysReg.Projected.Read07e
