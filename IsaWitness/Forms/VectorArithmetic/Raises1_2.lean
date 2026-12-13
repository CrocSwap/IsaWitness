module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SuqaddScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SuqaddScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SuqaddScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MlsVector.raiseKinds_ok :
    Forms.VectorArithmetic.MlsVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MlsVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqxtnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqxtnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqxtnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Sminv.raiseKinds_ok :
    Forms.VectorArithmetic.Sminv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Sminv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UdotElement.raiseKinds_ok :
    Forms.VectorArithmetic.UdotElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UdotElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.SshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrunVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrunVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmeqZeroScalar.raiseKinds_ok :
    Forms.VectorArithmetic.CmeqZeroScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmeqZeroScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Saddlv.raiseKinds_ok :
    Forms.VectorArithmetic.Saddlv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Saddlv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmulhVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmulhVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmulhVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rev32.raiseKinds_ok :
    Forms.VectorArithmetic.Rev32.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rev32.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshrVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrshrVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshrVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
