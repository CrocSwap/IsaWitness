module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UqshrnVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SdotVector.drawsSafe_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmeqZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqnegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqsubVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SsraVector.drawsSafe_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgtZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmullElement.drawsSafe_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

-- `ds_walk` recurses past the default depth on this form.
set_option maxRecDepth 20000 in
theorem Forms.VectorArithmetic.Urecpe.drawsSafe_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
