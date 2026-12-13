module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SliVector.writes_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SliVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Subhn.writes_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Subhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SabdVector.writes_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabdVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UminVector.writes_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UminVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Shrn.writes_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Shrn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmaxVector.writes_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmaxVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqabsVector.writes_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqabsVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmlalElement.writes_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlalElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabdlVector.writes_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabdlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhVector.writes_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
