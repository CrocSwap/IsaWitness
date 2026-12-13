module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SrshrScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SrshrScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrshrScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsdotVector.raiseKinds_ok :
    Forms.VectorArithmetic.UsdotVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsdotVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Umaxp.raiseKinds_ok :
    Forms.VectorArithmetic.Umaxp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Umaxp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmlalVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmlalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmlalVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmltZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmltZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmltZeroScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
