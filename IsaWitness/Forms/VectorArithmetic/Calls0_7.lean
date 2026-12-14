module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmeqReg.calls_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmeqReg.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.calls_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmlslIndexedScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.CmtstScalar.calls_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.CmtstScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.ShlVector.calls_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.ShlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.calls_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqdmulhElementScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddScalar.calls_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Saddw.calls_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Saddw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsqaddScalar.calls_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrshlVector.calls_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrshlVector.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
