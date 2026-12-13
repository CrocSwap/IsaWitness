module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SrshrScalar.writes_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsdotVector.writes_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsdotVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Umaxp.writes_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Umaxp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmlalVector.writes_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmltZeroScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
