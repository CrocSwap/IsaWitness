module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LogicalShift.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalShift.Orn.raiseKinds_ok :
    Forms.LogicalShift.Orn.data.AllProgs
      (·.Raises Forms.LogicalShift.Orn.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Eon.raiseKinds_ok :
    Forms.LogicalShift.Eon.data.AllProgs
      (·.Raises Forms.LogicalShift.Eon.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Ands.raiseKinds_ok :
    Forms.LogicalShift.Ands.data.AllProgs
      (·.Raises Forms.LogicalShift.Ands.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Bics.raiseKinds_ok :
    Forms.LogicalShift.Bics.data.AllProgs
      (·.Raises Forms.LogicalShift.Bics.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Bic.raiseKinds_ok :
    Forms.LogicalShift.Bic.data.AllProgs
      (·.Raises Forms.LogicalShift.Bic.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.And.raiseKinds_ok :
    Forms.LogicalShift.And.data.AllProgs
      (·.Raises Forms.LogicalShift.And.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Eor.raiseKinds_ok :
    Forms.LogicalShift.Eor.data.AllProgs
      (·.Raises Forms.LogicalShift.Eor.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalShift.Orr.raiseKinds_ok :
    Forms.LogicalShift.Orr.data.AllProgs
      (·.Raises Forms.LogicalShift.Orr.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
