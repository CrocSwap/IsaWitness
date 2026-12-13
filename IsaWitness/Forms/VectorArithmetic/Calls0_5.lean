module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SabalVector.calls_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.calls_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmullIndexedScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rshrn.calls_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rshrn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeZero.calls_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rev64.calls_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rev64.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ushll.calls_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ushll.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rev16.calls_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rev16.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsraVector.calls_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsraVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlahElementScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqxtnVector.calls_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqxtnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshrVector.calls_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SriScalar.calls_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SriScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
