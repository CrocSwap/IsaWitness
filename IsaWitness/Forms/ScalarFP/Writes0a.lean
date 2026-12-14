module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.writes_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpuFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.writes_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs
      (·.Writes Forms.ScalarFP.FromIntScaled.Ucvtf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.MinMax.Fmin.writes_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.Writes Forms.ScalarFP.MinMax.Fmin.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtnu.writes_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtnu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FmovGen.writes_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.Writes Forms.ScalarFP.FmovGen.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.writes_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.Fabs.writes_ok :
    Forms.ScalarFP.Fabs.data.AllProgs (·.Writes Forms.ScalarFP.Fabs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.writes_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmsHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpsFullVector.writes_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fdiv.writes_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.Writes Forms.ScalarFP.Fdiv.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpuFullVector.writes_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpuFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtauFullScalar.writes_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtauFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.writes_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnsFullScalar.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs
      (·.Writes Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.writes_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnsFullVector.writes_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.writes_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsFullScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.writes_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs
      (·.Writes Forms.ScalarFP.ToIntScaled.Fcvtzs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtzu.writes_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtzu.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtzs.writes_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtzs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fjcvtzs.writes_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.Writes Forms.ScalarFP.Fjcvtzs.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.writes) := by
  wk_walk


theorem Forms.ScalarFP.MinMax.Fminnm.writes_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
      (·.Writes Forms.ScalarFP.MinMax.Fminnm.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.writes_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpuHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmsHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtn.writes_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtn.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.writes_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
      (·.Writes Forms.ScalarFP.NegatedArithmetic.Fmsub.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.writes_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpsHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcsel.writes_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.Writes Forms.ScalarFP.Fcsel.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.writes_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmsFullScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
