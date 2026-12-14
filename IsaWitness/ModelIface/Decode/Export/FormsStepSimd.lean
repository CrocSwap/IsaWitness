/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepSimd` (D934 / D937)

Exports `FormData.Step` equations for the SIMD/FP half of `Forms.Open.step` (`ct-1`).
Initial slice: `SimdKit` + `VectorLogical` register forms (9/15: `And`, `BicReg`, `Orn`,
`OrrReg`, `Bif`, `Bit`, `Bsl`, `Eor`, `Not`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Export.FormsStepSimd

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogical (
  step_and step_bicReg step_orn step_orrReg
  step_bif step_bit step_bsl step_eor)

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot (step_not)

end IsaWitness.Export.FormsStepSimd
