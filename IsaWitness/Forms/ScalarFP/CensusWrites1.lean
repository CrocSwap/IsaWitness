/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.ScalarFP.Fmadd.census_writes_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fccmpe.census_writes_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.census_writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Ucvtf.census_writes_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.MinMax.Fmax.census_writes_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtauHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fsub.census_writes_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.FcvtzsFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcmpe.census_writes_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmsFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FmovImm.census_writes_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.FcvtasFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnuFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fadd.census_writes_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.census_writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.census_writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fmov.census_writes_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64z.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
