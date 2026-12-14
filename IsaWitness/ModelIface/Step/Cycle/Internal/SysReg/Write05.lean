/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.WriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg

namespace IsaWitness.ModelIface.Step.SysReg.Write05
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b
#sysreg_write_gt ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a
#sysreg_write_gt ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d

end IsaWitness.ModelIface.Step.SysReg.Write05
