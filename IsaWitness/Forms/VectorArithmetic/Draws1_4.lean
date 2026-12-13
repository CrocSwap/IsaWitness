module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqrdmlshElementVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Smaxp.drawsSafe_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Shll.drawsSafe_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UshlScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uaddlp.drawsSafe_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Addv.drawsSafe_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Usubl.drawsSafe_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cmhs.drawsSafe_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UabalVector.drawsSafe_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
