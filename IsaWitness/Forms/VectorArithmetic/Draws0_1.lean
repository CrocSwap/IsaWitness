module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UmlslElement.drawsSafe_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uadalp.drawsSafe_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MlsElement.drawsSafe_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SubScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SminVector.drawsSafe_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UshrScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Umaxv.drawsSafe_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqxtnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Ummla.drawsSafe_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Clz.drawsSafe_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Sadalp.drawsSafe_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SdotElement.drawsSafe_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
