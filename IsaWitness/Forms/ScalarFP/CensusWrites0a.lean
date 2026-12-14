/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.census_writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.census_writes_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.MinMax.Fmin.census_writes_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtnu.census_writes_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.census_writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FmovGen.census_writes_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.census_writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.Fabs.census_writes_ok :
    Forms.ScalarFP.Fabs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpsFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fdiv.census_writes_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpuFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtauFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.census_writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnsFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.census_writes_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.census_writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtzu.census_writes_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtzs.census_writes_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fjcvtzs.census_writes_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.MinMax.Fminnm.census_writes_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtn.census_writes_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.census_writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcsel.census_writes_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.census_writes_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

end
end IsaWitness.Forms.Impl
