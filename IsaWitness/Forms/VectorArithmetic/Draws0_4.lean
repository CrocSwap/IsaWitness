module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmhsScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AbsVector.drawsSafe_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshrnScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cnt.drawsSafe_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SshrScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SmlslElement.drawsSafe_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Sshll.drawsSafe_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmlalElement.drawsSafe_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
