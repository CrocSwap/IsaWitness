module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.Uminv.raiseKinds_ok :
    Forms.VectorArithmetic.Uminv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uminv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cmtst.raiseKinds_ok :
    Forms.VectorArithmetic.Cmtst.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cmtst.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqshlImmediateScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqshlImmediateScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SubVector.raiseKinds_ok :
    Forms.VectorArithmetic.SubVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SubVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AbsScalar.raiseKinds_ok :
    Forms.VectorArithmetic.AbsScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AbsScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UrshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uminp.raiseKinds_ok :
    Forms.VectorArithmetic.Uminp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uminp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SrshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshlImmediateVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshlImmediateVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsraScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UsraScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsraScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmhiScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmhiScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmhiScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtReg.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtReg.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtReg.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
