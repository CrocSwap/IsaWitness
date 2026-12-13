module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.AddpVector.writes_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddpVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabaVector.writes_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabaVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsqaddVector.writes_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqxtnVector.writes_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqxtnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmlslVector.writes_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlslVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrshlScalar.writes_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rsubhn.writes_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rsubhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rbit.writes_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rbit.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqsubScalar.writes_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqsubScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.writes_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshrnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Addhn.writes_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Addhn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MlaElement.writes_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MlaElement.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
