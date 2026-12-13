module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqsubVector.writes_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.writes_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtunScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrsraScalar.writes_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.writes_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqRegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.writes_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullIndexedVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeReg.writes_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeReg.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SsraScalar.writes_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.writes_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslIndexedVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sminp.writes_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sminp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.NegVector.writes_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.NegVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlalScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.writes_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrnScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
