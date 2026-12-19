/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read05e
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_ab17ee4b9b9152f9
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_ab354cbb8f86428d
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_bcfc64cd2c6760f8
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_d23e4db3dd4c8878
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_dd0fbaf64169b322
#sysreg_proj_gt ArmFull.Functions.SPMSELR_EL0_SysRegRead_423f70f41ec02ca1
#sysreg_proj_gt ArmFull.Functions.TPIDR2_EL0_SysRegRead_71cf61d7c1b2b93d
#sysreg_proj_gt ArmFull.Functions.TPIDRRO_EL0_SysRegRead_914a0b925fac624e

end IsaWitness.ModelIface.Step.SysReg.Projected.Read05e
