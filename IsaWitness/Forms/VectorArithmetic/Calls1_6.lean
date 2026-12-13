module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Uminv.calls_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uminv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Cmtst.calls_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Cmtst.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.calls_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshlImmediateScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SubVector.calls_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AbsScalar.calls_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AbsScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshlScalar.calls_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uminp.calls_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uminp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshlVector.calls_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.calls_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqshlImmediateVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsraScalar.calls_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsraScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmhiScalar.calls_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmhiScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmgtReg.calls_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmgtReg.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
