/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read07f
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b184c6ea62674df7
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b19d7fec0ca1e05a
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_b5481b68c98a55a0
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_c06031c8baa68012
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_c8256ab91500d7f3
#sysreg_proj_gt ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_d44d986d5aa5ac28
#sysreg_proj_gt ArmFull.Functions.AMUSERENR_EL0_SysRegRead_72607d8d9c634200

end IsaWitness.ModelIface.Step.SysReg.Projected.Read07f
