/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.PmuReadFamily
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read04a
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.CCSIDR2_EL1_SysRegRead_7161997c851583ee
#sysreg_proj_gt ArmFull.Functions.CNTPCT_EL0_SysRegRead_30a0e264d583fe56
#sysreg_proj_gt ArmFull.Functions.CTR_EL0_SysRegRead_17103694dd49566e
#sysreg_proj_gt ArmFull.Functions.ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d
#sysreg_proj_gt ArmFull.Functions.ID_AA64MMFR1_EL1_SysRegRead_8e0c46321a1a5a47
#sysreg_proj_gt ArmFull.Functions.ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97
#sysreg_proj_gt ArmFull.Functions.ID_MMFR0_EL1_SysRegRead_911dfac1545c3c44
#sysreg_proj_gt ArmFull.Functions.PMCNTENSET_EL0_SysRegRead_4d90af887d9c8c94
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921 pmuTypeRead 13

end IsaWitness.ModelIface.Step.SysReg.Projected.Read04a
end
