module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtpuHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpuHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.calls_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasFullVector.calls_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasFullVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtpsHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtl.calls_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtl.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.calls_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtasHalfScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtxnScalar.calls_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs (·.Calls Forms.ScalarFP.FcvtxnScalar.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtps.calls_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtps.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.calls_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.Calls Forms.ScalarFP.FcvtnsHalfVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.calls_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.Calls Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.FcvtxnVector.calls_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs (·.Calls Forms.ScalarFP.FcvtxnVector.data.calls) := by
  ck_walk

theorem Forms.ScalarFP.Fcvtns.calls_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.Calls Forms.ScalarFP.Fcvtns.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
