/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.DivideCond

/-!
# [X] ModelIface.Decode export: `step` for `Divide` (2) + `Conditional` (8) = 10 forms
-/

@[expose] public section
namespace IsaWitness.Export.FormsStep.DivideCond

export IsaWitness.ModelIface.Decode.FormsStep.DivideCond
  (step_sdiv step_udiv step_csel step_csinc step_csinv step_csneg step_ccmn_reg step_ccmp_reg
      step_ccmn_imm step_ccmp_imm)

end IsaWitness.Export.FormsStep.DivideCond
