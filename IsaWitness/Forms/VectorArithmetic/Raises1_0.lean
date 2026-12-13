module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmlalVector.raiseKinds_ok :
    Forms.VectorArithmetic.SmlalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmlalVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqaddScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqaddScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqaddScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SmullVector.raiseKinds_ok :
    Forms.VectorArithmetic.SmullVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqabsScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqabsScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqabsScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshrnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshrnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshrnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshrunScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshrunScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshrunScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqrshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqrshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqrshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AddpScalar.raiseKinds_ok :
    Forms.VectorArithmetic.AddpScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AddpScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Usubw.raiseKinds_ok :
    Forms.VectorArithmetic.Usubw.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Usubw.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UhsubVector.raiseKinds_ok :
    Forms.VectorArithmetic.UhsubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UhsubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SudotElement.raiseKinds_ok :
    Forms.VectorArithmetic.SudotElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SudotElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlshElementScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshElementScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
