module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UdotVector.drawsSafe_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.PmulVector.drawsSafe_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.drawsSafe_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqshlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Cmhi.drawsSafe_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqxtunVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.AddVector.drawsSafe_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SabdlVector.drawsSafe_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UmlslVector.drawsSafe_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
