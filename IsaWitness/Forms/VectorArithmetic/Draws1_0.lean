module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmlalVector.drawsSafe_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqaddScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SmullVector.drawsSafe_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqabsScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshrnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshrunScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqrshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AddpScalar.drawsSafe_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Usubw.drawsSafe_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UhsubVector.drawsSafe_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SudotElement.drawsSafe_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
