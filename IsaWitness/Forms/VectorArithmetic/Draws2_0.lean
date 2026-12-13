module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqsubVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtunScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgeReg.drawsSafe_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Sminp.drawsSafe_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.NegVector.drawsSafe_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
