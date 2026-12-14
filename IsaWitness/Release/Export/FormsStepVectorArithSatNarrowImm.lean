/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatNarrow1
public import IsaWitness.Release.FormsStep.VectorArithSatNarrow2
public import IsaWitness.Release.FormsStep.VectorArithSatNarrow3
public import IsaWitness.Release.FormsStep.VectorArithSatImm

/-! # Release.Export.FormsStepVectorArithSatNarrowImm: `FormData.Step` for 21 Sat forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepVectorArithSatNarrowImm
export IsaWitness.Release.FormsStep.VectorArithSatNarrow1 (
  step_SqxtnScalar step_SqxtnVector
  step_SqxtunScalar step_SqxtunVector
  step_UqxtnScalar step_UqxtnVector
)
export IsaWitness.Release.FormsStep.VectorArithSatNarrow2 (
  step_SqshrnScalar step_SqshrnVector
  step_SqrshrnScalar step_SqshrunScalar
  step_SqshrunVector
)
export IsaWitness.Release.FormsStep.VectorArithSatNarrow3 (
  step_SqrshrunScalar step_UqshrnScalar
  step_UqshrnVector step_UqrshrnScalar
)
export IsaWitness.Release.FormsStep.VectorArithSatImm (
  step_SqshlImmediateScalar step_SqshlImmediateVector
  step_SqshluImmediateScalar step_SqshluImmediateVector
  step_UqshlImmediateScalar step_UqshlImmediateVector
)
end IsaWitness.Release.Export.FormsStepVectorArithSatNarrowImm
