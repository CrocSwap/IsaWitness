/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read05d
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_2a6f6484aeebace8
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_3bbdde355e317836
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_3e60f4578776ee77
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_47746fabe04a4008
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_6629043b009838f2
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_678889e62977a375
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_7ed464eec50f477f
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_9efab29059e715cc

end IsaWitness.ModelIface.Step.SysReg.Projected.Read05d
