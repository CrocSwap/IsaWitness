module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtzsFullVector.writes_ok :
    Forms.ScalarFP.FcvtzsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcmpe.writes_ok :
    Forms.ScalarFP.Fcmpe.data.AllProgs (·.Writes Forms.ScalarFP.Fcmpe.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtmsFullVector.writes_ok :
    Forms.ScalarFP.FcvtmsFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtmsFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FmovImm.writes_ok :
    Forms.ScalarFP.FmovImm.data.AllProgs (·.Writes Forms.ScalarFP.FmovImm.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIVector.writes_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnuHalfVector.writes_ok :
    Forms.ScalarFP.FcvtnuHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnuHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.writes_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintZ.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtzuFullScalar.writes_ok :
    Forms.ScalarFP.FcvtzuFullScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtzuFullScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
