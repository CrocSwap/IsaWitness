module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtzsFullVector.calls_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcmpe.calls_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.Calls Forms.ScalarFP.Fcmpe.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsFullVector.calls_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FmovImm.calls_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.Calls Forms.ScalarFP.FmovImm.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.calls_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.calls_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtzuFullScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
