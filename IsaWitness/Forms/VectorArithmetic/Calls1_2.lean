module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SuqaddScalar.calls_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SuqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlsVector.calls_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlsVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtnScalar.calls_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sminv.calls_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sminv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UdotElement.calls_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UdotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SshlVector.calls_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshrunVector.calls_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshrunVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqZeroScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddlv.calls_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddlv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.calls_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmulhVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rev32.calls_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rev32.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UrshrVector.calls_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UrshrVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
