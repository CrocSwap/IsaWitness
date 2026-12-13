module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmeqReg.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqReg.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqReg.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlslIndexedScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlslIndexedScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmtstScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmtstScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmtstScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.ShlVector.raiseKinds_ok :
    Forms.VectorArithmetic.ShlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.ShlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmulhElementScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmulhElementScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmulhElementScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AddScalar.raiseKinds_ok :
    Forms.VectorArithmetic.AddScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AddScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Saddw.raiseKinds_ok :
    Forms.VectorArithmetic.Saddw.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Saddw.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsqaddScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UsqaddScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsqaddScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshlVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
