module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fabs.drawsSafe_ok :
    Forms.ScalarFP.Fabs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fdiv.drawsSafe_ok :
    Forms.ScalarFP.Fdiv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtauFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
