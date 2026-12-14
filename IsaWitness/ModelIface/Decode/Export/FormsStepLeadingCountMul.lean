/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LeadingCountMul

/-!
# [X] ModelIface.Decode export: `step` for `LeadingCount` (2) + `Multiply` (6) + `MultiplySubLong`
    (2)
-/

@[expose] public section
namespace IsaWitness.Export.FormsStep.LeadingCountMul

export IsaWitness.ModelIface.Decode.FormsStep.LeadingCountMul
  (step_cls step_clz step_madd step_msub step_smaddl step_umaddl step_smsubl step_umsubl
      step_smulh step_umulh)

end IsaWitness.Export.FormsStep.LeadingCountMul
