module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.MlaVector.raiseKinds_ok :
    Forms.VectorArithmetic.MlaVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MlaVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Raddhn.raiseKinds_ok :
    Forms.VectorArithmetic.Raddhn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Raddhn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SliScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SliScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SliScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ssubl.raiseKinds_ok :
    Forms.VectorArithmetic.Ssubl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ssubl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Smmla.raiseKinds_ok :
    Forms.VectorArithmetic.Smmla.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Smmla.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Saddlp.raiseKinds_ok :
    Forms.VectorArithmetic.Saddlp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Saddlp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmltZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmltZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmltZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmulhElementVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmulhElementVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmulhElementVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
