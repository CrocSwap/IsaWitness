/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatLong1
public import IsaWitness.Release.FormsStep.VectorArithSatLong2
public import IsaWitness.Release.FormsStep.VectorArithSatIdx

/-! # Release.Export.FormsStepVectorArithSatLongIdx: `FormData.Step` for 20 Sat forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepVectorArithSatLongIdx
export IsaWitness.Release.FormsStep.VectorArithSatLong1 (
  step_SqdmullScalar step_SqdmullVector
  step_SqdmlalScalar step_SqdmlalVector
  step_SqdmlslScalar step_SqdmlslVector
)
export IsaWitness.Release.FormsStep.VectorArithSatLong2 (
  step_SqdmullIndexedScalar step_SqdmullIndexedVector
  step_SqdmlalIndexedScalar step_SqdmlalIndexedVector
  step_SqdmlslIndexedScalar step_SqdmlslIndexedVector
)
export IsaWitness.Release.FormsStep.VectorArithSatIdx (
  step_SqdmulhElementScalar step_SqdmulhElementVector
  step_SqrdmulhElementScalar step_SqrdmulhElementVector
  step_SqrdmlahElementScalar step_SqrdmlahElementVector
  step_SqrdmlshElementScalar step_SqrdmlshElementVector
)
end IsaWitness.Release.Export.FormsStepVectorArithSatLongIdx
