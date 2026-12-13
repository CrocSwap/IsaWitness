module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmeqReg.writes_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqReg.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslIndexedScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmtstScalar.writes_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmtstScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShlVector.writes_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.writes_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhElementScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AddScalar.writes_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Saddw.writes_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Saddw.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsqaddScalar.writes_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshlVector.writes_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshlVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
