/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorTransferDupIns
public import IsaWitness.Release.FormsStep.VectorTransferMoveTbl

/-! # Release.Export.FormsStepVectorTransfer: `FormData.Step` for all 9 VectorTransfer forms -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepVectorTransfer
export IsaWitness.Release.FormsStep.VectorTransferDupIns (
  step_DupScalar step_DupVector step_DupGeneral step_InsVector step_InsGeneral
)
export IsaWitness.Release.FormsStep.VectorTransferMoveTbl (
  step_Smov step_Umov step_Tbl step_Tbx
)
end IsaWitness.Release.Export.FormsStepVectorTransfer
