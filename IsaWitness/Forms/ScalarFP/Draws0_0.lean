module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint64x.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FromIntScaled.Ucvtf.drawsSafe_ok :
    Forms.ScalarFP.FromIntScaled.Ucvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fmin.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fmin.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtnu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtnu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FmovGen.drawsSafe_ok :
    Forms.ScalarFP.FmovGen.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
