module
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqrdmlshElementVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlshElementVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrshrunScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrshrunScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrshrunScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Smaxp.raiseKinds_ok :
    Forms.VectorArithmetic.Smaxp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Smaxp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Shll.raiseKinds_ok :
    Forms.VectorArithmetic.Shll.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Shll.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.UrshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UshlScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UshlScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UshlScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uaddlp.raiseKinds_ok :
    Forms.VectorArithmetic.Uaddlp.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uaddlp.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Addv.raiseKinds_ok :
    Forms.VectorArithmetic.Addv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Addv.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Usubl.raiseKinds_ok :
    Forms.VectorArithmetic.Usubl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Usubl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cmhs.raiseKinds_ok :
    Forms.VectorArithmetic.Cmhs.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cmhs.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UabalVector.raiseKinds_ok :
    Forms.VectorArithmetic.UabalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UabalVector.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
