module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqrdmlshElementVector.calls_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshElementVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.calls_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrunScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Smaxp.calls_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Smaxp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Shll.calls_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs (·.Calls Forms.VectorArithmetic.Shll.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshlVector.calls_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqaddVector.calls_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UshlScalar.calls_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddlp.calls_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddlp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Addv.calls_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs (·.Calls Forms.VectorArithmetic.Addv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Usubl.calls_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Usubl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cmhs.calls_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs (·.Calls Forms.VectorArithmetic.Cmhs.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabalVector.calls_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabalVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
