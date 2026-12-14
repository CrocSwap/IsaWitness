/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatImm
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighA
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighB
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongVec
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongElt
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowXtn
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowShrnA
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowShrnB

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepSurge2` (D1005 / D1006)

Exports `FormsStep` step equations for the remaining 44 saturating `VectorArithmetic`
forms owned by `surge-program-a` (zero overlap with `ct-1` or `FormsStepSurge`):
- `VectorArithSatImm` (6): `Sqshl`, `Sqshlu`, `Uqshl` immediate (scalar + vector).
- `VectorArithSatIndexedHighA` (4): `Sqdmulh`, `Sqrdmulh` element (scalar + vector).
- `VectorArithSatIndexedHighB` (4): `Sqrdmlah`, `Sqrdmlsh` element (scalar + vector).
- `VectorArithSatLongVec` (6): `Sqdmull`, `Sqdmlal`, `Sqdmlsl` (scalar + vector).
- `VectorArithSatLongElt` (6): `Sqdmull`, `Sqdmlal`, `Sqdmlsl` indexed (scalar + vector).
- `VectorArithSatNarrowXtn` (6): `Sqxtn`, `Sqxtun`, `Uqxtn` (scalar + vector).
- `VectorArithSatNarrowShrnA` (6): `Sqshrn`, `Sqrshrn`, `Sqshrun` (scalar + vector).
- `VectorArithSatNarrowShrnB` (6): `Sqrshrun`, `Uqshrn`, `Uqrshrn` (scalar + vector).
-/
