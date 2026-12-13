module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Uminv.writes_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uminv.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cmtst.writes_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Cmtst.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.writes_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlImmediateScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SubVector.writes_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AbsScalar.writes_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AbsScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UrshlScalar.writes_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Uminp.writes_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Uminp.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SrshlVector.writes_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SrshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.writes_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlImmediateVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UsraScalar.writes_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UsraScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmhiScalar.writes_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmhiScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtReg.writes_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtReg.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
