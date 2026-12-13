module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SliVector.drawsSafe_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Subhn.drawsSafe_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SabdVector.drawsSafe_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UminVector.drawsSafe_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.Shrn.drawsSafe_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SmaxVector.drawsSafe_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqabsVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SmlalElement.drawsSafe_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.drawsSafe_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.UabdlVector.drawsSafe_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.VectorArithmetic.SqdmulhVector.drawsSafe_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
