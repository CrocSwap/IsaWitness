module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqdmullVector.calls_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqsubScalar.calls_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqsubScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrunVector.calls_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrunVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.calls_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalIndexedVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmleZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SriVector.calls_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SriVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmullVector.calls_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmullVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshlScalar.calls_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrsraScalar.calls_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshrnVector.calls_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshrnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddlv.calls_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddlv.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
