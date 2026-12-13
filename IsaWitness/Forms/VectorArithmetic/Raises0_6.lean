module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SqaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrsraVector.raiseKinds_ok :
    Forms.VectorArithmetic.SrsraVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrsraVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmullScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmullScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmullScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqshlVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqshlVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqshlVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqaddScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UqaddScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqaddScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqnegVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqnegVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqnegVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmlalVector.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmlalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmlalVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Cls.raiseKinds_ok :
    Forms.VectorArithmetic.Cls.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Cls.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Uaddl.raiseKinds_ok :
    Forms.VectorArithmetic.Uaddl.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Uaddl.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UrshrScalar.raiseKinds_ok :
    Forms.VectorArithmetic.UrshrScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UrshrScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrhaddVector.raiseKinds_ok :
    Forms.VectorArithmetic.SrhaddVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrhaddVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Smaxv.raiseKinds_ok :
    Forms.VectorArithmetic.Smaxv.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Smaxv.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
