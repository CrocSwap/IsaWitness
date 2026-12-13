module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

end
end IsaWitness.Forms.Impl
