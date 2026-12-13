module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UsdotElement.raiseKinds_ok :
    Forms.VectorArithmetic.UsdotElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsdotElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshrnVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshrnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshrnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ushl.raiseKinds_ok :
    Forms.VectorArithmetic.Ushl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ushl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlahElementVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SshrVector.raiseKinds_ok :
    Forms.VectorArithmetic.SshrVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SshrVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UabdVector.raiseKinds_ok :
    Forms.VectorArithmetic.UabdVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UabdVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmulhElementVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmulhElementVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshluImmediateScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshluImmediateScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrnVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Saddl.raiseKinds_ok :
    Forms.VectorArithmetic.Saddl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Saddl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ssubw.raiseKinds_ok :
    Forms.VectorArithmetic.Ssubw.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ssubw.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
