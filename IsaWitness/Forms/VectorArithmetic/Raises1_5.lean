module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UdotVector.raiseKinds_ok :
    Forms.VectorArithmetic.UdotVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UdotVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalIndexedScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalIndexedScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalIndexedScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.PmulVector.raiseKinds_ok :
    Forms.VectorArithmetic.PmulVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.PmulVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlshVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgeZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmgeZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgeZeroScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cmhi.raiseKinds_ok :
    Forms.VectorArithmetic.Cmhi.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cmhi.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtunVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtunVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtunVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AddVector.raiseKinds_ok :
    Forms.VectorArithmetic.AddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SabdlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SabdlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SabdlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmlslVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmlslVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmlslVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmulhElementScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmulhElementScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmulhElementScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
