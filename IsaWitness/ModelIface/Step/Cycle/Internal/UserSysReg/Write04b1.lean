/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Write04b1
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_write_gt ArmFull.Functions.RMR_EL3_SysRegWrite_d2303115883d7964
#sysreg_proj_write_gt ArmFull.Functions.SCXTNUM_EL0_SysRegWrite_9142402a828d0db8
#sysreg_proj_write_gt ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8
#sysreg_proj_write_gt ArmFull.Functions.TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0
#sysreg_proj_write_gt ArmFull.Functions.TPIDR_EL0_SysRegWrite_0cc7097850c46a2a

end IsaWitness.ModelIface.Step.SysReg.Projected.Write04b1
