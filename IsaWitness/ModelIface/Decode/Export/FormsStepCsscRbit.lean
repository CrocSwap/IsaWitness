/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CsscRbit

/-!
# [X] ModelIface.Decode export: `step` for `Reversal.Rbit` (1) + `Cssc` (7) = 8 forms
-/

@[expose] public section
namespace IsaWitness.Export.FormsStep.CsscRbit

export IsaWitness.ModelIface.Decode.FormsStep.CsscRbit
  (step_rbit step_abs step_cnt step_ctz step_smax step_smin step_umax step_umin)

end IsaWitness.Export.FormsStep.CsscRbit
