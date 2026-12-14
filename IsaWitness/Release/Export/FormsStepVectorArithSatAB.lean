/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatA1
public import IsaWitness.Release.FormsStep.VectorArithSatA2
public import IsaWitness.Release.FormsStep.VectorArithSatB1
public import IsaWitness.Release.FormsStep.VectorArithSatB2
public import IsaWitness.Release.FormsStep.VectorArithSatB3

/-! # Release.Export.FormsStepVectorArithSatAB: `FormData.Step` for 39 Sat forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepVectorArithSatAB
export IsaWitness.Release.FormsStep.VectorArithSatA1 (
  step_SqaddScalar step_SqaddVector step_UqaddScalar
  step_UqaddVector step_SqsubScalar step_SqsubVector
  step_UqsubScalar step_UqsubVector
)
export IsaWitness.Release.FormsStep.VectorArithSatA2 (
  step_SuqaddScalar step_SuqaddVector step_UsqaddScalar
  step_UsqaddVector step_SqabsScalar step_SqabsVector
  step_SqnegScalar step_SqnegVector
)
export IsaWitness.Release.FormsStep.VectorArithSatB1 (
  step_SqshlScalar step_SqshlVector step_UqshlScalar
  step_UqshlVector step_SqrshlScalar step_SqrshlVector
  step_UqrshlScalar step_UqrshlVector
)
export IsaWitness.Release.FormsStep.VectorArithSatB2 (
  step_SshlScalar step_SshlVector step_SrshlScalar
  step_SrshlVector step_UrshlScalar step_UrshlVector
  step_UshlScalar
)
export IsaWitness.Release.FormsStep.VectorArithSatB3 (
  step_SqdmulhScalar step_SqdmulhVector step_SqrdmulhScalar
  step_SqrdmulhVector step_SqrdmlahScalar step_SqrdmlahVector
  step_SqrdmlshScalar step_SqrdmlshVector
)
end IsaWitness.Release.Export.FormsStepVectorArithSatAB
