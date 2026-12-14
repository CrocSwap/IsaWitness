/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepSimd` (D934 / D937)

Exports `FormData.Step` equations for the SIMD/FP half of `Forms.Open.step` (`ct-1`).
Current coverage (20/409):
- `VectorLogical` (13/15): `And`, `BicReg`, `Orn`, `OrrReg`, `Bif`, `Bit`, `Bsl`, `Eor`, `Not`,
  `BicImm`, `OrrImm`, `Mvni`, `Movi`.
- `VectorPermute` (7/7): `Ext`, `Trn1`, `Trn2`, `Uzp1`, `Uzp2`, `Zip1`, `Zip2`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Export.FormsStepSimd

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogical (
  step_and step_bicReg step_orn step_orrReg
  step_bif step_bit step_bsl step_eor)

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot (step_not)

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm (
  step_bicImm step_orrImm step_mvni step_movi)

export IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt (step_ext)

export IsaWitness.ModelIface.Decode.FormsStep.VectorPermute (
  step_trn1 step_trn2 step_uzp1 step_uzp2 step_zip1 step_zip2)

end IsaWitness.Export.FormsStepSimd
