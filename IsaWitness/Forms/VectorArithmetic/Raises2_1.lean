module
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table2`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Urecpe.raiseKinds_ok :
    Forms.VectorArithmetic.Urecpe.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Urecpe.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshrnVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqshrnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshrnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshluImmediateVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshluImmediateVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SdotVector.raiseKinds_ok :
    Forms.VectorArithmetic.SdotVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SdotVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmeqZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqnegScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqnegScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqnegScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqsubVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqsubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqsubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SsraVector.raiseKinds_ok :
    Forms.VectorArithmetic.SsraVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SsraVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmullElement.raiseKinds_ok :
    Forms.VectorArithmetic.UmullElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmullElement.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
