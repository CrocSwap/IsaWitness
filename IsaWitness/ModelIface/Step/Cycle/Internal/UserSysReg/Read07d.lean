/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read07d
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_e352be1aa751f006
#sysreg_proj_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_fb04d104547be6cf
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_0cc4dde298f89021
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_109f5242c6f95a4b
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_141bbfd1d5e601d1
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER0_EL0_SysRegRead_4f032bbf168e91d3
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_02ccdb3991a6241f
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_04bf025f6505940b

end IsaWitness.ModelIface.Step.SysReg.Projected.Read07d
