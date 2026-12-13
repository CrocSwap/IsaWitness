module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.UmlslElement.raiseKinds_ok :
    Forms.VectorArithmetic.UmlslElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UmlslElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uadalp.raiseKinds_ok :
    Forms.VectorArithmetic.Uadalp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uadalp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.MlsElement.raiseKinds_ok :
    Forms.VectorArithmetic.MlsElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.MlsElement.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SubScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SubScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SubScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SminVector.raiseKinds_ok :
    Forms.VectorArithmetic.SminVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SminVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UshrScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UshrScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UshrScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Umaxv.raiseKinds_ok :
    Forms.VectorArithmetic.Umaxv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Umaxv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqxtnScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqxtnScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqxtnScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ummla.raiseKinds_ok :
    Forms.VectorArithmetic.Ummla.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ummla.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Clz.raiseKinds_ok :
    Forms.VectorArithmetic.Clz.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Clz.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Sadalp.raiseKinds_ok :
    Forms.VectorArithmetic.Sadalp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Sadalp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SdotElement.raiseKinds_ok :
    Forms.VectorArithmetic.SdotElement.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SdotElement.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
