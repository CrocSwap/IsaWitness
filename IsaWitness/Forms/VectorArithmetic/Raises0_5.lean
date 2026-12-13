module
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorArithmetic.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorArithmetic.SabalVector.raiseKinds_ok :
    Forms.VectorArithmetic.SabalVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SabalVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqdmullIndexedScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqdmullIndexedScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqdmullIndexedScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rshrn.raiseKinds_ok :
    Forms.VectorArithmetic.Rshrn.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rshrn.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.CmgeZero.raiseKinds_ok :
    Forms.VectorArithmetic.CmgeZero.data.AllProgs
      (·.Raises Forms.VectorArithmetic.CmgeZero.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rev64.raiseKinds_ok :
    Forms.VectorArithmetic.Rev64.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rev64.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Ushll.raiseKinds_ok :
    Forms.VectorArithmetic.Ushll.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Ushll.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.Rev16.raiseKinds_ok :
    Forms.VectorArithmetic.Rev16.data.AllProgs
      (·.Raises Forms.VectorArithmetic.Rev16.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UsraVector.raiseKinds_ok :
    Forms.VectorArithmetic.UsraVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UsraVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SqrdmlahElementScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SqrdmlahElementScalar.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.UqxtnVector.raiseKinds_ok :
    Forms.VectorArithmetic.UqxtnVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.UqxtnVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SrshrVector.raiseKinds_ok :
    Forms.VectorArithmetic.SrshrVector.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SrshrVector.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorArithmetic.SriScalar.raiseKinds_ok :
    Forms.VectorArithmetic.SriScalar.data.AllProgs
      (·.Raises Forms.VectorArithmetic.SriScalar.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
