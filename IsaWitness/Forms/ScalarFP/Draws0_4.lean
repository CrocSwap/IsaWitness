module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.FcvtzsHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtzsHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.drawsSafe_ok :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtasHalfVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtasHalfVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.NegatedArithmetic.Fnmadd.drawsSafe_ok :
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtauFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtauFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcmp.drawsSafe_ok :
    Forms.ScalarFP.Fcmp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuFullVector.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuFullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtau.drawsSafe_ok :
    Forms.ScalarFP.Fcvtau.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtnsHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtnsHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32z.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.ToIntScaled.Fcvtzu.drawsSafe_ok :
    Forms.ScalarFP.ToIntScaled.Fcvtzu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
