module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.CmhsScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmhsScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmhsScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshlImmediateScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshlImmediateScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlahScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlahScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlahScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.AbsVector.raiseKinds_ok :
    Forms.VectorArithmetic.AbsVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.AbsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshrnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqshrnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshrnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cnt.raiseKinds_ok :
    Forms.VectorArithmetic.Cnt.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cnt.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmulhScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmulhScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmulhScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SshrScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SshrScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SshrScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SmlslElement.raiseKinds_ok :
    Forms.VectorArithmetic.SmlslElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SmlslElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Sshll.raiseKinds_ok :
    Forms.VectorArithmetic.Sshll.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Sshll.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UmlalElement.raiseKinds_ok :
    Forms.VectorArithmetic.UmlalElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmlalElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgtZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmgtZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgtZeroScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
