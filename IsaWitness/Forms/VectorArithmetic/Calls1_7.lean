module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.MlaVector.calls_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlaVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Raddhn.calls_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Raddhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshlScalar.calls_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SliScalar.calls_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SliScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Ssubl.calls_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Ssubl.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Smmla.calls_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Smmla.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddlp.calls_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddlp.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmltZero.calls_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmltZero.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.calls_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhElementVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
