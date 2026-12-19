/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read03a
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5
#sysreg_proj_gt ArmFull.Functions.DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf
#sysreg_proj_gt ArmFull.Functions.DCZID_EL0_SysRegRead_9bb2971f34b1558f
#sysreg_proj_gt ArmFull.Functions.DLR_EL0_SysRegRead_635696e4f590448d
#sysreg_proj_gt ArmFull.Functions.ID_ISAR0_EL1_SysRegRead_24c5894e067c2865
#sysreg_proj_gt ArmFull.Functions.ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e
#sysreg_proj_gt ArmFull.Functions.ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb
#sysreg_proj_gt ArmFull.Functions.ID_PFR0_EL1_SysRegRead_51a48b3c62008265
#sysreg_proj_gt ArmFull.Functions.MVFR1_EL1_SysRegRead_ac66b9abd61faeb2

end IsaWitness.ModelIface.Step.SysReg.Projected.Read03a
end
