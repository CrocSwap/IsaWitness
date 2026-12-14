/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg

namespace IsaWitness.ModelIface.Step.SysReg.Read04e
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3
#sysreg_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12
#sysreg_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38
#sysreg_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b
#sysreg_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de
#sysreg_gt ArmFull.Functions.PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c
#sysreg_gt ArmFull.Functions.SPMOVSCLR_EL0_SysRegRead_f68ae6919a317d03
#sysreg_gt ArmFull.Functions.SSBS_SysRegRead_2e7b32f98c2852d5

end IsaWitness.ModelIface.Step.SysReg.Read04e
end
