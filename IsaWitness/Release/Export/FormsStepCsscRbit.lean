/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.CsscRbit

/-!
# [X] Release export: `FormData.Step` for `Reversal.Rbit` (1) + `Cssc` (7) = 8 forms
-/

@[expose] public section
namespace IsaWitness.Release.Export.FormsStepCsscRbit

export IsaWitness.Release.FormsStep.CsscRbit
  (step_rbit_data step_abs_data step_cnt_data step_ctz_data step_smax_data step_smin_data
      step_umax_data step_umin_data)

end IsaWitness.Release.Export.FormsStepCsscRbit
