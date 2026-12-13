module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.NegatedArithmetic.Fnmsub.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzs.drawsSafe_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtzu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtzu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtzs.drawsSafe_ok :
    Forms.ScalarFP.Fcvtzs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fjcvtzs.drawsSafe_ok :
    Forms.ScalarFP.Fjcvtzs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
