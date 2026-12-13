module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.AddpVector.calls_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddpVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UabaVector.calls_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UabaVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UsqaddVector.calls_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UsqaddVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqxtnVector.calls_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqxtnVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmlslVector.calls_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlslVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SrshlScalar.calls_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SrshlScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rsubhn.calls_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Rsubhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Rbit.calls_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs (·.Calls Forms.VectorArithmetic.Rbit.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqsubScalar.calls_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqsubScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.calls_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Addhn.calls_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Addhn.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.MlaElement.calls_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.MlaElement.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
