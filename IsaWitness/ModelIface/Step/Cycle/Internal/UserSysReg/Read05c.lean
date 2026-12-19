/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read05c
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_proj_gt ArmFull.Functions.POR_EL0_SysRegRead_b50bc065c1491be2
#sysreg_proj_gt ArmFull.Functions.RMR_EL3_SysRegRead_412ca53e076c7a6e
#sysreg_proj_gt ArmFull.Functions.RNDRRS_SysRegRead_8cd65845e0b85be3
#sysreg_proj_gt ArmFull.Functions.RNDR_SysRegRead_cb03dcf786233956
#sysreg_proj_gt ArmFull.Functions.SCXTNUM_EL0_SysRegRead_73b90ab9431e2a86
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_17c3b03e92e863c8
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_21440ea7cf979c85
#sysreg_proj_gt ArmFull.Functions.SPMEVCNTR_EL0_SysRegRead_2a5f7477440a0d8c

end IsaWitness.ModelIface.Step.SysReg.Projected.Read05c
