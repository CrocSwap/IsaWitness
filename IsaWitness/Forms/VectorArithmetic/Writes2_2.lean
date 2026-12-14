module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqdmullVector.writes_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqsubScalar.writes_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqsubScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrunVector.writes_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrunVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.writes_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalIndexedVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmleZeroScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SriVector.writes_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SriVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmullVector.writes_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmullVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshlScalar.writes_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrsraScalar.writes_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.writes_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddlv.writes_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddlv.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
