module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UmlslElement.calls_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlslElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Uadalp.calls_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Uadalp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlsElement.calls_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlsElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SubScalar.calls_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SubScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SminVector.calls_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SminVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UshrScalar.calls_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Umaxv.calls_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Umaxv.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqxtnScalar.calls_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqxtnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ummla.calls_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ummla.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Clz.calls_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs (·.Calls Forms.VectorArithmetic.Clz.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Sadalp.calls_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Sadalp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SdotElement.calls_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SdotElement.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
