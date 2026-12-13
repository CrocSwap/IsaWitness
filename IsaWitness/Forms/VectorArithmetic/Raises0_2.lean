module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SliVector.raiseKinds_ok :
    Forms.VectorArithmetic.SliVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SliVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Subhn.raiseKinds_ok :
    Forms.VectorArithmetic.Subhn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Subhn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SabdVector.raiseKinds_ok :
    Forms.VectorArithmetic.SabdVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SabdVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UminVector.raiseKinds_ok :
    Forms.VectorArithmetic.UminVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UminVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Shrn.raiseKinds_ok :
    Forms.VectorArithmetic.Shrn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Shrn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SmaxVector.raiseKinds_ok :
    Forms.VectorArithmetic.SmaxVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmaxVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlahVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlahVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlahVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqabsVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqabsVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqabsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SmlalElement.raiseKinds_ok :
    Forms.VectorArithmetic.SmlalElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmlalElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmulhScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmulhScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmulhScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UabdlVector.raiseKinds_ok :
    Forms.VectorArithmetic.UabdlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UabdlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmulhVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmulhVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmulhVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
