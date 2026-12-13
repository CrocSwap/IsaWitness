module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqsubVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqsubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqsubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtunScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtunScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtunScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UrsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmeqRegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqRegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqRegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmullIndexedVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmullIndexedVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgeReg.raiseKinds_ok :
    Forms.VectorArithmetic.CmgeReg.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgeReg.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlslIndexedVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlslIndexedVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlslIndexedVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Sminp.raiseKinds_ok :
    Forms.VectorArithmetic.Sminp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Sminp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.NegVector.raiseKinds_ok :
    Forms.VectorArithmetic.NegVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.NegVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrnScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
