module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Urecpe.writes_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Urecpe.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqshrnVector.writes_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqshrnVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshlScalar.writes_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.writes_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshluImmediateVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SdotVector.writes_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SdotVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmeqZero.writes_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmeqZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqnegScalar.writes_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqnegScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqsubVector.writes_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.writes_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrshlScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SsraVector.writes_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SsraVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.CmgtZero.writes_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Writes Forms.VectorArithmetic.CmgtZero.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UmullElement.writes_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UmullElement.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
