module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.MlaVector.drawsSafe_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Raddhn.drawsSafe_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SliScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Ssubl.drawsSafe_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Smmla.drawsSafe_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Saddlp.drawsSafe_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmltZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
