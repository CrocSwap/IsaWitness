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

namespace IsaWitness.ModelIface.Step.SysReg.Projected.Read04c
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_303aca4655281092 pmuTypeRead 0
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8 pmuTypeRead 28
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_49df7d27e017454d pmuTypeRead 3
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa pmuTypeRead 12
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31 pmuTypeRead 11
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_59df350d04568b64 pmuTypeRead 7
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985 pmuTypeRead 16
#pmu_proj_gt ArmFull.Functions.PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b pmuTypeRead 29

end IsaWitness.ModelIface.Step.SysReg.Projected.Read04c
end
