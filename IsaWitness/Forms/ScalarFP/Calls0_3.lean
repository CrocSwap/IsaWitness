module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.MinMax.Fminnm.calls_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs
      (·.Calls Forms.ScalarFP.MinMax.Fminnm.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.calls_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtn.calls_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtn.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.calls_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.calls_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs
      (·.Calls Forms.ScalarFP.NegatedArithmetic.Fmsub.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcsel.calls_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.Calls Forms.ScalarFP.Fcsel.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.calls_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtmsFullScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fneg.calls_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.Calls Forms.ScalarFP.Fneg.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
