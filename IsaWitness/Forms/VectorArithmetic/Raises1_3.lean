module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SmullElement.raiseKinds_ok :
    Forms.VectorArithmetic.SmullElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmullElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlslScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlslScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlslScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrhaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrhaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrhaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtRegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtRegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtRegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MulVector.raiseKinds_ok :
    Forms.VectorArithmetic.MulVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MulVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.ShaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.ShaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.ShaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.ShlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.ShlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.ShlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SabaVector.raiseKinds_ok :
    Forms.VectorArithmetic.SabaVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SabaVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MulElement.raiseKinds_ok :
    Forms.VectorArithmetic.MulElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MulElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmaxVector.raiseKinds_ok :
    Forms.VectorArithmetic.UmaxVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmaxVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmleZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmleZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmleZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrsraVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrsraVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrsraVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
