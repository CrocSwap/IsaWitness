module
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LogicalImm.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalImm.Eor.raiseKinds_ok :
    Forms.LogicalImm.Eor.data.AllProgs
      (·.Raises Forms.LogicalImm.Eor.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalImm.And.raiseKinds_ok :
    Forms.LogicalImm.And.data.AllProgs
      (·.Raises Forms.LogicalImm.And.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalImm.Orr.raiseKinds_ok :
    Forms.LogicalImm.Orr.data.AllProgs
      (·.Raises Forms.LogicalImm.Orr.data.raiseKinds) := by
  rk_walk

theorem Forms.LogicalImm.Ands.raiseKinds_ok :
    Forms.LogicalImm.Ands.data.AllProgs
      (·.Raises Forms.LogicalImm.Ands.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
