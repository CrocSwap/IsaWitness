module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmeqReg.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmtstScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.ShlVector.drawsSafe_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AddScalar.drawsSafe_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Saddw.drawsSafe_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UsqaddScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
