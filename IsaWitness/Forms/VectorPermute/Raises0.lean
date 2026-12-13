module
public import IsaWitness.Forms.VectorPermute.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.VectorPermute.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.VectorPermute.Zip1.raiseKinds_ok :
    Forms.VectorPermute.Zip1.data.AllProgs
      (·.Raises Forms.VectorPermute.Zip1.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Trn2.raiseKinds_ok :
    Forms.VectorPermute.Trn2.data.AllProgs
      (·.Raises Forms.VectorPermute.Trn2.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Trn1.raiseKinds_ok :
    Forms.VectorPermute.Trn1.data.AllProgs
      (·.Raises Forms.VectorPermute.Trn1.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Uzp1.raiseKinds_ok :
    Forms.VectorPermute.Uzp1.data.AllProgs
      (·.Raises Forms.VectorPermute.Uzp1.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Zip2.raiseKinds_ok :
    Forms.VectorPermute.Zip2.data.AllProgs
      (·.Raises Forms.VectorPermute.Zip2.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Ext.raiseKinds_ok :
    Forms.VectorPermute.Ext.data.AllProgs
      (·.Raises Forms.VectorPermute.Ext.data.raiseKinds) := by
  rk_walk

theorem Forms.VectorPermute.Uzp2.raiseKinds_ok :
    Forms.VectorPermute.Uzp2.data.AllProgs
      (·.Raises Forms.VectorPermute.Uzp2.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
