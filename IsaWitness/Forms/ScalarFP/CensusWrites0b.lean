/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.ScalarFP.Fneg.census_writes_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.FcvtzsHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.census_writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtasHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.census_writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtauFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcmp.census_writes_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmuFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtau.census_writes_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.census_writes_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.Fcvtms.census_writes_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtas.census_writes_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fccmp.census_writes_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtmu.census_writes_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.census_writes_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.census_writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fmul.census_writes_ok :
    Forms.ScalarFP.Fmul.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Scvtf.census_writes_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.FcvtpuHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.census_writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtasFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtl.census_writes_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtxnScalar.census_writes_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtps.census_writes_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.census_writes_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtxnVector.census_writes_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtns.census_writes_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.ScalarFP.FromIntScaled.Scvtf.census_writes_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvtpu.census_writes_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.census_writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.census_writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.Fcvt.census_writes_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.census_writes_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.ScalarFP.FcvtzuFullVector.census_writes_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

end
end IsaWitness.Forms.Impl
