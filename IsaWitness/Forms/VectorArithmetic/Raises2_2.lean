module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqdmullVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmullVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlshScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqsubScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqsubScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqsubScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshrunVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshrunVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshrunVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalIndexedVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalIndexedVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmleZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmleZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmleZeroScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SriVector.raiseKinds_ok :
    Forms.VectorArithmetic.SriVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SriVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmullVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmullVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmullVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SrsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqrshrnVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqrshrnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uaddlv.raiseKinds_ok :
    Forms.VectorArithmetic.Uaddlv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uaddlv.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
