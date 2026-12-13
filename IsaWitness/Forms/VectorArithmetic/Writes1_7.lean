module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.MlaVector.writes_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlaVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Raddhn.writes_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Raddhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.writes_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SliScalar.writes_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SliScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ssubl.writes_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ssubl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Smmla.writes_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Smmla.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddlp.writes_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddlp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmltZero.writes_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmltZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.writes_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhElementVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
