module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqshlImmediateVector.calls_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlImmediateVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ursqrte.calls_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ursqrte.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShsubVector.calls_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.calls_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgeRegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SuqaddVector.calls_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SuqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Xtn.calls_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs (·.Calls Forms.VectorArithmetic.Xtn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslVector.calls_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uaddw.calls_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uaddw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Usmmla.calls_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Usmmla.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UhaddVector.calls_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UhaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UshrVector.calls_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UshrVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.NegScalar.calls_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.NegScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
