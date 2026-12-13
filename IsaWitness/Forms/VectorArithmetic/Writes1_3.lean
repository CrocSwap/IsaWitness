module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmullElement.writes_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmullElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.writes_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmlslScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrhaddVector.writes_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrhaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.writes_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtRegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MulVector.writes_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MulVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShaddVector.writes_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.ShlScalar.writes_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.ShlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SabaVector.writes_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabaVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.MulElement.writes_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.MulElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmaxVector.writes_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmaxVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmleZero.writes_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmleZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrsraVector.writes_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrsraVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
