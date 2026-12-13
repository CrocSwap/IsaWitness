module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtasFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtasFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtpsFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtpsFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintA.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fadd.drawsSafe_ok :
    Forms.ScalarFP.Fadd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuFullScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuFullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintZVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmul.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fmov.drawsSafe_ok :
    Forms.ScalarFP.Fmov.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
