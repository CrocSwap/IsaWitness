/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg

namespace IsaWitness.ModelIface.Step.SysReg.Read00
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#sysreg_gt ArmFull.Functions.AIDR_EL1_SysRegRead_3367279f59657745
#sysreg_gt ArmFull.Functions.CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6
#sysreg_gt ArmFull.Functions.CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac
#sysreg_gt ArmFull.Functions.CNTVCT_EL0_SysRegRead_1d562372e622baf9
#sysreg_gt ArmFull.Functions.FPSR_SysRegRead_f0c8f9b942affbc0
#sysreg_gt ArmFull.Functions.ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417
#sysreg_gt ArmFull.Functions.ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4
#sysreg_gt ArmFull.Functions.ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9
#sysreg_gt ArmFull.Functions.ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
#sysreg_gt ArmFull.Functions.ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b
#sysreg_gt ArmFull.Functions.ID_ISAR2_EL1_SysRegRead_b7383eed8683183b
#sysreg_gt ArmFull.Functions.ID_MMFR2_EL1_SysRegRead_8d15523f6def058f
#sysreg_gt ArmFull.Functions.ID_MMFR4_EL1_SysRegRead_f8caea53c1015428
#sysreg_gt ArmFull.Functions.MIDR_EL1_SysRegRead_5aac357d91bc3b98
#sysreg_gt ArmFull.Functions.MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3
#sysreg_gt ArmFull.Functions.PMICFILTR_EL0_SysRegRead_b736a151969b8c3c
#sysreg_gt ArmFull.Functions.PMICNTR_EL0_SysRegRead_468ebcab1dcb0580
#sysreg_gt ArmFull.Functions.PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43
#sysreg_gt ArmFull.Functions.REVIDR_EL1_SysRegRead_ec0a78562653e4de
#sysreg_gt ArmFull.Functions.RMR_EL1_SysRegRead_9adb359c4ff7cc32
#sysreg_gt ArmFull.Functions.RVBAR_EL2_SysRegRead_4cac2371e78214e1
#sysreg_gt ArmFull.Functions.SPMCNTENSET_EL0_SysRegRead_d76b56a27ec0166e

end IsaWitness.ModelIface.Step.SysReg.Read00
