module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtpuHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpuHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.writes_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtasFullVector.writes_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasFullVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtpsHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtl.writes_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtl.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.writes_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtasHalfScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtxnScalar.writes_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtxnScalar.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtps.writes_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtps.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.writes_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtnsHalfVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.writes_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs
      (·.Writes Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.FcvtxnVector.writes_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs
      (·.Writes Forms.ScalarFP.FcvtxnVector.data.writes) := by
  wk_walk

theorem Forms.ScalarFP.Fcvtns.writes_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.Writes Forms.ScalarFP.Fcvtns.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
