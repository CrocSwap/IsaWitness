/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatAdd
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatSub
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMixedAdd
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNegAbs
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMulHigh
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMulHighAcc
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatShiftSat
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatShiftWrap

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepSurge` (D1005 / D1006)

Exports `FormsStep` step equations for saturating `VectorArithmetic` and `VariableShift`
forms owned by `surge-program-a` (zero overlap with `ct-1`'s `Export/FormsStepSimd.lean`):
- `VectorArithSatAdd` (4): `SqaddScalar`, `SqaddVector`, `UqaddScalar`, `UqaddVector`.
- `VectorArithSatSub` (4): `SqsubScalar`, `SqsubVector`, `UqsubScalar`, `UqsubVector`.
- `VectorArithSatMixedAdd` (4): `SuqaddScalar`, `SuqaddVector`, `UsqaddScalar`, `UsqaddVector`.
- `VectorArithSatNegAbs` (4): `SqabsScalar`, `SqabsVector`, `SqnegScalar`, `SqnegVector`.
- `VectorArithSatMulHigh` (4): `SqdmulhScalar`, `SqdmulhVector`, `SqrdmulhScalar`, `SqrdmulhVector`.
- `VectorArithSatMulHighAcc` (4): `SqrdmlahScalar`, `SqrdmlahVector`,
  `SqrdmlshScalar`, `SqrdmlshVector`.
- `VectorArithSatShiftSat` (8): `Sqshl`, `Uqshl`, `Sqrshl`, `Uqrshl` (scalar + vector).
- `VectorArithSatShiftWrap` (7): `Sshl`, `Srshl`, `Urshl` (scalar + vector), `UshlScalar`.
-/
