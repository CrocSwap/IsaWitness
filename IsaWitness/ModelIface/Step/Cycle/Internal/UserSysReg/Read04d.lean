/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.PmuReadFamily
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read04d
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_74117943f83c7293 pmuTypeRead 24
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204 pmuTypeRead 30
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_953a504769c668b0 pmuTypeRead 27
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c pmuTypeRead 9
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3 pmuTypeRead 22
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf pmuTypeRead 1
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df pmuTypeRead 20
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531 pmuTypeRead 17

end IsaWitness.ModelIface.Step.SysReg.Projected.Read04d
end
