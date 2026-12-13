module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmhsScalar.writes_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmhsScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.writes_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshlImmediateScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlahScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AbsVector.writes_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AbsVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshrnScalar.writes_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshrnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Cnt.writes_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs (·.Writes Forms.VectorArithmetic.Cnt.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.writes_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqdmulhScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SshrScalar.writes_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SshrScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmlslElement.writes_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlslElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Sshll.writes_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Sshll.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmlalElement.writes_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmlalElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.writes_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtZeroScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
