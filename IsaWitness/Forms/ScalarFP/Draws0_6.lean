module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtpuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtasFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtl.drawsSafe_ok :
    Forms.ScalarFP.Fcvtl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtasHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtxnScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtxnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtps.drawsSafe_ok :
    Forms.ScalarFP.Fcvtps.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintM.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtxnVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtxnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtns.drawsSafe_ok :
    Forms.ScalarFP.Fcvtns.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
