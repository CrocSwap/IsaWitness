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
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpToFixedA
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkM
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkN
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkP
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkZ
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpScaledToFixed
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpToFixed
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFromInt
public import IsaWitness.ModelIface.Decode.FormsStep.SimdFpFromFixed
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpPrecision
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpJsCvt
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFmovGen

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
PR 2 coverage (+56 → 107/130):
- `SimdFpToFixedA` (8): SIMD `Fcvtas/u` × {HalfScalar, FullScalar, HalfVector, FullVector}.
- `SimdFpBulkM/N/P/Z` (32): SIMD `Fcvt{m,n,p,z}{s,u}` × 4.
- `SimdFpScaledToFixed` (4): SIMD `Fcvtzs/u` fixed-point × {SISD, SIMD}.
- `ScalarFpToFixed` (12): Scalar `Fcvt{a,m,n,p,z}{s,u}` (10) + `Fcvtzs/u` fix (2).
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

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpToFixedA (
  step_fcvtasHalfScalar step_fcvtasFullScalar step_fcvtasHalfVector step_fcvtasFullVector
  step_fcvtauHalfScalar step_fcvtauFullScalar step_fcvtauHalfVector step_fcvtauFullVector)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkM (
  step_fcvtmsHalfScalar step_fcvtmsFullScalar step_fcvtmsHalfVector step_fcvtmsFullVector
  step_fcvtmuHalfScalar step_fcvtmuFullScalar step_fcvtmuHalfVector step_fcvtmuFullVector)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkN (
  step_fcvtnsHalfScalar step_fcvtnsFullScalar step_fcvtnsHalfVector step_fcvtnsFullVector
  step_fcvtnuHalfScalar step_fcvtnuFullScalar step_fcvtnuHalfVector step_fcvtnuFullVector)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkP (
  step_fcvtpsHalfScalar step_fcvtpsFullScalar step_fcvtpsHalfVector step_fcvtpsFullVector
  step_fcvtpuHalfScalar step_fcvtpuFullScalar step_fcvtpuHalfVector step_fcvtpuFullVector)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpBulkZ (
  step_fcvtzsHalfScalar step_fcvtzsFullScalar step_fcvtzsHalfVector step_fcvtzsFullVector
  step_fcvtzuHalfScalar step_fcvtzuFullScalar step_fcvtzuHalfVector step_fcvtzuFullVector)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpScaledToFixed (
  step_fcvtzs_fix_sisd step_fcvtzs_fix_simd step_fcvtzu_fix_sisd step_fcvtzu_fix_simd)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpToFixed (
  step_fcvtas step_fcvtau step_fcvtms step_fcvtmu step_fcvtns step_fcvtnu step_fcvtps step_fcvtpu
  step_fcvtzs step_fcvtzu step_fcvtzsFix step_fcvtzuFix)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFromInt (
  step_scvtf step_ucvtf step_scvtfFix step_ucvtfFix)

export IsaWitness.ModelIface.Decode.FormsStep.SimdFpFromFixed (
  step_scvtf_sisd_half step_scvtf_sisd_float step_scvtf_simd_half step_scvtf_simd_float
  step_ucvtf_sisd_half step_ucvtf_sisd_float step_ucvtf_simd_half step_ucvtf_simd_float
  step_scvtf_fix_sisd step_scvtf_fix_simd step_ucvtf_fix_sisd step_ucvtf_fix_simd)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpPrecision (
  step_fcvt step_fcvtl step_fcvtn step_fcvtxn_sisd step_fcvtxn_simd)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpJsCvt (
  step_fjcvtzs)

export IsaWitness.ModelIface.Decode.FormsStep.ScalarFpFmovGen (
  step_fmovGen)

end IsaWitness.Export.FormsStepFp
