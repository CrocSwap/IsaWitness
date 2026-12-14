module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqrdmlshElementVector.writes_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshElementVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.writes_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshrunScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Smaxp.writes_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Smaxp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Shll.writes_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Shll.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshlVector.writes_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqaddVector.writes_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqaddVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UshlScalar.writes_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uaddlp.writes_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uaddlp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Addv.writes_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Addv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Usubl.writes_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Usubl.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cmhs.writes_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Cmhs.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UabalVector.writes_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UabalVector.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
