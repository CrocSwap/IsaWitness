module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SabalVector.writes_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SabalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.writes_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmullIndexedScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rshrn.writes_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rshrn.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgeZero.writes_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgeZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rev64.writes_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rev64.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Ushll.writes_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Ushll.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Rev16.writes_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Rev16.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsraVector.writes_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsraVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahElementScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqxtnVector.writes_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqxtnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrshrVector.writes_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshrVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SriScalar.writes_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SriScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
