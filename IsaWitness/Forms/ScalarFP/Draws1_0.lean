module
public import IsaWitness.Forms.ScalarFP.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fmadd.drawsSafe_ok :
    Forms.ScalarFP.Fmadd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintN.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fccmpe.drawsSafe_ok :
    Forms.ScalarFP.Fccmpe.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Ucvtf.drawsSafe_ok :
    Forms.ScalarFP.Ucvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ScalarRoundIntegral.FrintX.drawsSafe_ok :
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fmax.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fmax.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtauHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fsub.drawsSafe_ok :
    Forms.ScalarFP.Fsub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
