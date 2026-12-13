module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.AddpVector.raiseKinds_ok :
    Forms.VectorArithmetic.AddpVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AddpVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UabaVector.raiseKinds_ok :
    Forms.VectorArithmetic.UabaVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UabaVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsqaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.UsqaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsqaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtnVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SmlslVector.raiseKinds_ok :
    Forms.VectorArithmetic.SmlslVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmlslVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rsubhn.raiseKinds_ok :
    Forms.VectorArithmetic.Rsubhn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rsubhn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rbit.raiseKinds_ok :
    Forms.VectorArithmetic.Rbit.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rbit.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqsubScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqsubScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqsubScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqrshrnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqrshrnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqrshrnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Addhn.raiseKinds_ok :
    Forms.VectorArithmetic.Addhn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Addhn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MlaElement.raiseKinds_ok :
    Forms.VectorArithmetic.MlaElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MlaElement.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
