module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqshlImmediateVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.ShsubVector.drawsSafe_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SuqaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Xtn.drawsSafe_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlslVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uaddw.drawsSafe_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Usmmla.drawsSafe_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UhaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UshrVector.drawsSafe_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.NegScalar.drawsSafe_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

-- `ds_walk` recurses past the default depth on this form.
set_option maxRecDepth 20000 in
theorem Forms.VectorArithmetic.Ursqrte.drawsSafe_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
