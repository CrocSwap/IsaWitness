/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SubpFlag

/-!
# [X] ModelIface.Decode export: `step` for `SubtractPointer` (2) + `FlagManipulate` (5) = 7 forms
-/

@[expose] public section
namespace IsaWitness.Export.FormsStep.SubpFlag

export IsaWitness.ModelIface.Decode.FormsStep.SubpFlag
  (step_subp step_subps step_axflag step_cfinv step_xaflag step_rmif step_setf)

end IsaWitness.Export.FormsStep.SubpFlag
