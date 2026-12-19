/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Write04a2
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_9c9ce3a923ecf708
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_b2918213479c6eeb
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51
#sysreg_proj_write_gt ArmFull.Functions.SPMSELR_EL0_SysRegWrite_3811b80bc21b4614

end IsaWitness.ModelIface.Step.SysReg.Projected.Write04a2
