/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Write04a1
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_3653857cd3f8b570
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_4e419851d7f8c37f
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_5ea3d20a15000ec4
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_824f3bcfe3c44081
#sysreg_proj_write_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49

end IsaWitness.ModelIface.Step.SysReg.Projected.Write04a1
