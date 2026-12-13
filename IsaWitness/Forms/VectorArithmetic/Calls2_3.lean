module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SrshrScalar.calls_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshrScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsdotVector.calls_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsdotVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Umaxp.calls_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Umaxp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UmlalVector.calls_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UmlalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.calls_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmltZeroScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
