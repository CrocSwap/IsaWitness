module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.MinMax.Fminnm.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fminnm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtn.drawsSafe_ok :
    Forms.ScalarFP.Fcvtn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fmsub.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintI.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcsel.drawsSafe_ok :
    Forms.ScalarFP.Fcsel.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fneg.drawsSafe_ok :
    Forms.ScalarFP.Fneg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintP.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
