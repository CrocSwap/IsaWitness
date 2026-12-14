module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmlalVector.calls_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmlalVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqaddScalar.calls_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqaddScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SmullVector.calls_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SmullVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqabsScalar.calls_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqabsScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrnScalar.calls_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrnScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqshrunScalar.calls_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqshrunScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UqrshlVector.calls_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UqrshlVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.AddpScalar.calls_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.AddpScalar.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.Usubw.calls_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.Calls Forms.VectorArithmetic.Usubw.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.UhsubVector.calls_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.Calls Forms.VectorArithmetic.UhsubVector.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SudotElement.calls_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SudotElement.data.calls) := by
  ck_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.calls_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.Calls Forms.VectorArithmetic.SqrdmlshElementScalar.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
