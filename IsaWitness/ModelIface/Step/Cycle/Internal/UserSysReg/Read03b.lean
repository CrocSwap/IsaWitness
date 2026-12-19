/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read03b
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.NZCV_SysRegRead_66dd3f91dc048279
#sysreg_proj_gt ArmFull.Functions.PMCCNTR_EL0_SysRegRead_ec496c5d54ab7b85
#sysreg_proj_gt ArmFull.Functions.PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196
#sysreg_proj_gt ArmFull.Functions.PMUSERENR_EL0_SysRegRead_4984184853b93fa2
#sysreg_proj_gt ArmFull.Functions.RVBAR_EL1_SysRegRead_c839c12def98ebc4
#sysreg_proj_gt ArmFull.Functions.SMIDR_EL1_SysRegRead_35f7ac0cb705482a
#sysreg_proj_gt ArmFull.Functions.SPMCNTENCLR_EL0_SysRegRead_1114ed6fac10af30
#sysreg_proj_gt ArmFull.Functions.SPMCR_EL0_SysRegRead_8d094d8673390ddf
#sysreg_proj_gt ArmFull.Functions.SPMEVTYPER_EL0_SysRegRead_12d4102729189c27

end IsaWitness.ModelIface.Step.SysReg.Projected.Read03b
end
