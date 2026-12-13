module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmlalVector.writes_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmlalVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqaddScalar.writes_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqaddScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SmullVector.writes_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SmullVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqabsScalar.writes_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqabsScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrnScalar.writes_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrnScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqshrunScalar.writes_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqshrunScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UqrshlVector.writes_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UqrshlVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.AddpScalar.writes_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.AddpScalar.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.Usubw.writes_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.Writes Forms.VectorArithmetic.Usubw.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.UhsubVector.writes_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.Writes Forms.VectorArithmetic.UhsubVector.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SudotElement.writes_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SudotElement.data.writes) := by
  wk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.writes_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.Writes Forms.VectorArithmetic.SqrdmlshElementScalar.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
