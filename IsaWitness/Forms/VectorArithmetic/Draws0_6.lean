module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrsraVector.drawsSafe_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmullScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UqaddScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqnegVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cls.drawsSafe_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Uaddl.drawsSafe_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UrshrScalar.drawsSafe_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SrhaddVector.drawsSafe_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Smaxv.drawsSafe_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
