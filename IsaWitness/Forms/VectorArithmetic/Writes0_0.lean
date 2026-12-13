module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UsdotElement.writes_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsdotElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrnVector.writes_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ushl.writes_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ushl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahElementVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlScalar.writes_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshrVector.writes_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshrVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabdVector.writes_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabdVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.writes_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmulhElementVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.writes_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshluImmediateScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrnVector.writes_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddl.writes_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ssubw.writes_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ssubw.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
