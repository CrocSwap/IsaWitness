/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMove
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpSign
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpCompare
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMinMax
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpNegArith
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpRoundInt
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntHalf
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntFloat

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepFp` (D963)

Exports `FormData.Step` equations for `ScalarFP` (burn-5 share of `Forms.Open.step`).
PR 1 coverage (51/130):
- `ScalarFpMove` (3): `Fcsel`, `FmovImm`, `Fmov`.
- `ScalarFpSign` (2): `Fabs`, `Fneg`.
- `ScalarFpCompare` (4): `Fcmp`, `Fcmpe`, `Fccmp`, `Fccmpe`.
- `ScalarFpArith` (5): `Fadd`, `Fsub`, `Fmul`, `Fdiv`, `Fmadd`.
- `ScalarFpMinMax` (4): `Fmax`, `Fmaxnm`, `Fmin`, `Fminnm`.
- `ScalarFpNegArith` (4): `Fmsub`, `Fnmadd`, `Fnmsub`, `Fnmul`.
- `ScalarFpRoundInt` (11): `Frinta`, `Frinti`, `Frintm`, `Frintn`, `Frintp`, `Frintx`, `Frintz`,
  `Frint32x`, `Frint32z`, `Frint64x`, `Frint64z`.
- `SimdFpRoundIntN` (4): SIMD `Frint32x`, `Frint32z`, `Frint64x`, `Frint64z`.
- `SimdFpRoundIntHalf` (7): SIMD FP16 `Frinta/i/m/n/p/x/z`.
- `SimdFpRoundIntFloat` (7): SIMD FP32/64 `Frinta/i/m/n/p/x/z`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Export.FormsStepFp

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMove (
  step_fcsel step_fmovImm step_fmov)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpSign (
  step_fabs step_fneg)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpCompare (
  step_fcmp step_fcmpe step_fccmp step_fccmpe)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith (
  step_fadd step_fsub step_fmul step_fdiv step_fmadd)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMinMax (
  step_fmax step_fmaxnm step_fmin step_fminnm)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpNegArith (
  step_fmsub step_fnmadd step_fnmsub step_fnmul)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpRoundInt (
  step_frinta step_frinti step_frintm step_frintn step_frintp step_frintx step_frintz
  step_frint32x step_frint32z step_frint64x step_frint64z)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntN (
  step_frint32x_simd step_frint32z_simd step_frint64x_simd step_frint64z_simd)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntHalf (
  step_frinta_fp16 step_frinti_fp16 step_frintm_fp16 step_frintn_fp16
  step_frintp_fp16 step_frintx_fp16 step_frintz_fp16)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpRoundIntFloat (
  step_frinta_float step_frinti_float step_frintm_float step_frintn_float
  step_frintp_float step_frintx_float step_frintz_float)

end IsaWitness.Export.FormsStepFp
