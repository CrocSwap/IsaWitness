module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fabs.calls_ok :
    Forms.ScalarFP.Fabs.data.AllProgs (·.Calls Forms.ScalarFP.Fabs.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsFullVector.calls_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fdiv.calls_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.Calls Forms.ScalarFP.Fdiv.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuFullVector.calls_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtauFullScalar.calls_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtauFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsFullScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
