module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

theorem Forms.ScalarFP.Fneg.writes_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.Writes Forms.ScalarFP.Fneg.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
