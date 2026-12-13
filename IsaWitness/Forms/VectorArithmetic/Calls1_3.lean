module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmullElement.calls_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmullElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrhaddVector.calls_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrhaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.calls_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtRegScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MulVector.calls_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MulVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShaddVector.calls_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShlScalar.calls_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SabaVector.calls_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SabaVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MulElement.calls_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MulElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmaxVector.calls_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmaxVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmleZero.calls_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmleZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrsraVector.calls_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrsraVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
