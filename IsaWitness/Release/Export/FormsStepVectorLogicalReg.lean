/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorLogicalReg

/-! # Release.Export.FormsStepVectorLogicalReg: `FormData.Step` for 8 VectorLogical reg forms -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepVectorLogicalReg
export IsaWitness.Release.FormsStep.VectorLogicalReg (
  step_And step_BicReg step_Orn step_OrrReg step_Bif step_Bit step_Bsl step_Eor
)
end IsaWitness.Release.Export.FormsStepVectorLogicalReg
