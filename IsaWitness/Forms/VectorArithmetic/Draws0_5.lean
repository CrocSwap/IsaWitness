module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SabalVector.drawsSafe_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rshrn.drawsSafe_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgeZero.drawsSafe_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rev64.drawsSafe_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Ushll.drawsSafe_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Rev16.drawsSafe_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UsraVector.drawsSafe_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqxtnVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrshrVector.drawsSafe_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SriScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
