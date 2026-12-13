module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FromIntScaled.Scvtf.drawsSafe_ok :
    Forms.ScalarFP.FromIntScaled.Scvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtpu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtpu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvt.drawsSafe_ok :
    Forms.ScalarFP.Fcvt.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtauHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtzuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
