module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqsubVector.calls_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtunScalar.calls_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtunScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrsraScalar.calls_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.calls_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqRegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.calls_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullIndexedVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeReg.calls_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeReg.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SsraScalar.calls_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.calls_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslIndexedVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sminp.calls_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sminp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.NegVector.calls_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.NegVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlalScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.calls_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrnScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
