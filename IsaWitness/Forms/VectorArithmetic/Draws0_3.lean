module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.AddpVector.drawsSafe_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UabaVector.drawsSafe_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UsqaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtnVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SmlslVector.drawsSafe_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rsubhn.drawsSafe_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rbit.drawsSafe_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqsubScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Addhn.drawsSafe_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.MlaElement.drawsSafe_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
