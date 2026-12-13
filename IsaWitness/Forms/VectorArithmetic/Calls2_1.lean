module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Urecpe.calls_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Urecpe.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshrnVector.calls_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlScalar.calls_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.calls_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshluImmediateVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SdotVector.calls_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SdotVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqZero.calls_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqnegScalar.calls_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqnegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqsubVector.calls_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshlScalar.calls_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SsraVector.calls_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtZero.calls_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmullElement.calls_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmullElement.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
