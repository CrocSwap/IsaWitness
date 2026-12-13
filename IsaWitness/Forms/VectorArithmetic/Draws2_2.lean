module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqdmullVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqsubScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshrunVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SriVector.drawsSafe_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmullVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqrshrnVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uaddlv.drawsSafe_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
