/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.DivideCond

/-!
# [X] Release export: `FormData.Step` for `Divide` (2) + `Conditional` (8) = 10 forms
-/

@[expose] public section
namespace IsaWitness.Release.Export.FormsStepDivideCond

export IsaWitness.Release.FormsStep.DivideCond
  (step_sdiv_data step_udiv_data step_csel_data step_csinc_data step_csinv_data step_csneg_data
      step_ccmn_reg_data step_ccmp_reg_data step_ccmn_imm_data step_ccmp_imm_data)

end IsaWitness.Release.Export.FormsStepDivideCond
