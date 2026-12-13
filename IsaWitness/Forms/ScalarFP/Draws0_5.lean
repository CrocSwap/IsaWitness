module
public import IsaWitness.Forms.ScalarFP.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.ScalarFP.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.ScalarFP.Fcvtms.drawsSafe_ok :
    Forms.ScalarFP.Fcvtms.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtas.drawsSafe_ok :
    Forms.ScalarFP.Fcvtas.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fccmp.drawsSafe_ok :
    Forms.ScalarFP.Fccmp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fcvtmu.drawsSafe_ok :
    Forms.ScalarFP.Fcvtmu.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.FcvtmuHalfScalar.drawsSafe_ok :
    Forms.ScalarFP.FcvtmuHalfScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegral.FrintXVector.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.MinMax.Fmaxnm.drawsSafe_ok :
    Forms.ScalarFP.MinMax.Fmaxnm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.drawsSafe_ok :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Fmul.drawsSafe_ok :
    Forms.ScalarFP.Fmul.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.SimdRoundIntegralN.Frint32x.drawsSafe_ok :
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.ScalarFP.Scvtf.drawsSafe_ok :
    Forms.ScalarFP.Scvtf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
