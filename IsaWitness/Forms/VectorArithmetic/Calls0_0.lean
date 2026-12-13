module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UsdotElement.calls_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsdotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrnVector.calls_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ushl.calls_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs (·.Calls Forms.VectorArithmetic.Ushl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlScalar.calls_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshrVector.calls_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabdVector.calls_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabdVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.calls_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.calls_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshluImmediateScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrnVector.calls_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddl.calls_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ssubw.calls_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ssubw.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
