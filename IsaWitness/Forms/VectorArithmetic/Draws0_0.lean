module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UsdotElement.drawsSafe_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshrnVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Ushl.drawsSafe_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SshrVector.drawsSafe_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UabdVector.drawsSafe_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrnVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Saddl.drawsSafe_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Ssubw.drawsSafe_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
