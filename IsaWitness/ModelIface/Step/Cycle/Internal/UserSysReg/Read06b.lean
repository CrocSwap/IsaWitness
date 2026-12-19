/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read06b
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.ID_PFR2_EL1_SysRegRead_d9584bfc0ea04005
#sysreg_proj_gt ArmFull.Functions.PMCEID0_EL0_SysRegRead_f2e86782f8f3f9b7
#sysreg_proj_gt ArmFull.Functions.PMCEID1_EL0_SysRegRead_88fe472f132d5d45
#sysreg_proj_gt ArmFull.Functions.TCO_SysRegRead_fec6636824256193

end IsaWitness.ModelIface.Step.SysReg.Projected.Read06b
