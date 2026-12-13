module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Uminv.drawsSafe_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cmtst.drawsSafe_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SubVector.drawsSafe_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AbsScalar.drawsSafe_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uminp.drawsSafe_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UsraScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmhiScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtReg.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
