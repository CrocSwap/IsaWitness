/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.SubpFlag

/-!
# [X] Release export: `FormData.Step` for `SubtractPointer` (2) + `FlagManipulate` (5) = 7 forms
-/

@[expose] public section
namespace IsaWitness.Release.Export.FormsStepSubpFlag

export IsaWitness.Release.FormsStep.SubpFlag
  (step_subp_data step_subps_data step_axflag_data step_cfinv_data step_xaflag_data step_rmif_data
      step_setf_data)

end IsaWitness.Release.Export.FormsStepSubpFlag
