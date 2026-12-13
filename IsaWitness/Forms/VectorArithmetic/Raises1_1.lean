module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqshlImmediateVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlImmediateVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ursqrte.raiseKinds_ok :
    Forms.VectorArithmetic.Ursqrte.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ursqrte.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.ShsubVector.raiseKinds_ok :
    Forms.VectorArithmetic.ShsubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.ShsubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgeRegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmgeRegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgeRegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SuqaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.SuqaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SuqaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Xtn.raiseKinds_ok :
    Forms.VectorArithmetic.Xtn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Xtn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlslVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlslVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlslVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uaddw.raiseKinds_ok :
    Forms.VectorArithmetic.Uaddw.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uaddw.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Usmmla.raiseKinds_ok :
    Forms.VectorArithmetic.Usmmla.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Usmmla.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UhaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.UhaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UhaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UshrVector.raiseKinds_ok :
    Forms.VectorArithmetic.UshrVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UshrVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.NegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.NegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.NegScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
