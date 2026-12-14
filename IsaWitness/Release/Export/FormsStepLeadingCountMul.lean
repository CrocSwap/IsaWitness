/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.LeadingCountMul

/-!
# [X] Release export: `FormData.Step` for `LeadingCount` (2) + `Multiply` (6) + `MultiplySubLong`
    (2)
-/

@[expose] public section
namespace IsaWitness.Release.Export.FormsStepLeadingCountMul

export IsaWitness.Release.FormsStep.LeadingCountMul
  (step_cls_data step_clz_data step_madd_data step_msub_data step_smaddl_data step_umaddl_data
      step_smsubl_data step_umsubl_data step_smulh_data step_umulh_data)

end IsaWitness.Release.Export.FormsStepLeadingCountMul
