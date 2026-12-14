/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemEl0UndefinedGenerator
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section

public section

namespace IsaWitness.Std.UserView.Decode.SystemEl0Undefined
set_option Elab.async false
set_option linter.unusedSimpArgs false

#system_el0_undefined ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961
#system_el0_undefined ArmFull.Functions.TLBI_VAALE1IS_SysOpsWrite_74cf3deb93f9c490
#system_el0_undefined ArmFull.Functions.TLBI_VAALE1IS_SysOpsWrite_210660f1a7d14921

end IsaWitness.Std.UserView.Decode.SystemEl0Undefined
end
