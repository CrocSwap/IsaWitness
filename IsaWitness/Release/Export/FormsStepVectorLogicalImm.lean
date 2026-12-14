/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorLogicalImm

/-! # Release.Export.FormsStepVectorLogicalImm: `FormData.Step` for 7 VectorLogical forms -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepVectorLogicalImm
export IsaWitness.Release.FormsStep.VectorLogicalImm (
  step_Not step_BicImm step_OrrImm step_Mvni step_Movi
  step_FmovHalfImmediate step_FmovImmediate
)
end IsaWitness.Release.Export.FormsStepVectorLogicalImm
