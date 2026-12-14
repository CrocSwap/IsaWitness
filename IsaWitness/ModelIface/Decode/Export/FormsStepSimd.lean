/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepSimd` (D934 / D937)

Exports `FormData.Step` equations for the SIMD/FP half of `Forms.Open.step` (`ct-1`).
Current coverage (81/409):
- `VectorLogical` (13/15): `And`, `BicReg`, `Orn`, `OrrReg`, `Bif`, `Bit`, `Bsl`, `Eor`, `Not`,
  `BicImm`, `OrrImm`, `Mvni`, `Movi`.
- `VectorPermute` (7/7): `Ext`, `Trn1`, `Trn2`, `Uzp1`, `Uzp2`, `Zip1`, `Zip2`.
- `VectorArithmetic` (61/227):
  - Wrapping unary/binary (8): `Abs`/`Neg`/`Add`/`Sub` (scalar + vector).
  - Register compare (12): `CmeqReg`, `Cmtst`, `CmgeReg`, `CmgtReg`, `Cmhi`, `Cmhs` (scalar +
    vector).
  - Zero compare (10): `CmeqZero`, `CmgeZero`, `CmgtZero`, `CmleZero`, `CmltZero` (scalar +
    vector).
  - Extrema & abs-diff (12): `Smax`, `Smin`, `Umax`, `Umin`, `Smaxp`, `Sminp`, `Umaxp`, `Uminp`,
    `Saba`, `Sabd`, `Uaba`, `Uabd`.
  - Halving & pairwise add (7): `Shadd`, `Uhadd`, `Shsub`, `Uhsub`, `Srhadd`, `Urhadd`,
    `AddpVector`.
  - Disparate widening (12): `Saddl`, `Ssubl`, `Uaddl`, `Usubl`, `Saddw`, `Ssubw`, `Uaddw`,
    `Usubw`, `Sabal`, `Sabdl`, `Uabal`, `Uabdl`.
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

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap (
  step_absScalar step_absVector step_negScalar step_negVector
  step_addScalar step_addVector step_subScalar step_subVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg (
  step_cmeqRegScalar step_cmeqRegVector step_cmtstScalar step_cmtstVector
  step_cmgeRegScalar step_cmgeRegVector step_cmgtRegScalar step_cmgtRegVector
  step_cmhiScalar step_cmhiVector step_cmhsScalar step_cmhsVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero (
  step_cmeqZeroScalar step_cmeqZeroVector step_cmgeZeroScalar step_cmgeZeroVector
  step_cmgtZeroScalar step_cmgtZeroVector step_cmleZeroScalar step_cmleZeroVector
  step_cmltZeroScalar step_cmltZeroVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff (
  step_smaxVector step_sminVector step_umaxVector step_uminVector
  step_smaxp step_sminp step_umaxp step_uminp
  step_sabaVector step_sabdVector step_uabaVector step_uabdVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving (
  step_shaddVector step_uhaddVector step_shsubVector step_uhsubVector
  step_srhaddVector step_urhaddVector step_addpVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate (
  step_sabalVector step_sabdlVector step_uabalVector step_uabdlVector
  step_saddl step_ssubl step_uaddl step_usubl
  step_saddw step_ssubw step_uaddw step_usubw)

end IsaWitness.Export.FormsStepSimd
