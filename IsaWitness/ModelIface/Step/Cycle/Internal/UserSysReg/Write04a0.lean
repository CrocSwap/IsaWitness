/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Write04a0
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_00cca0c3f5f0c589
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_07ced952b9f9c26f
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_10b130ab758fd16f
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_27dc77fd10e2aefe
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_2ea680a33713cf5f

end IsaWitness.ModelIface.Step.SysReg.Projected.Write04a0
