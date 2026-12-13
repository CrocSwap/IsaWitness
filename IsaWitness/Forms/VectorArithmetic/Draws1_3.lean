module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmullElement.drawsSafe_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrhaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MulVector.drawsSafe_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.ShaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.ShlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SabaVector.drawsSafe_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MulElement.drawsSafe_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmaxVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmleZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrsraVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
