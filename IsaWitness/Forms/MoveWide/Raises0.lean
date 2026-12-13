module
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.MoveWide.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MoveWide.Movz.raiseKinds_ok :
    Forms.MoveWide.Movz.data.AllProgs
      (·.Raises Forms.MoveWide.Movz.data.raiseKinds) := by
  rk_walk

theorem Forms.MoveWide.Movk.raiseKinds_ok :
    Forms.MoveWide.Movk.data.AllProgs
      (·.Raises Forms.MoveWide.Movk.data.raiseKinds) := by
  rk_walk

theorem Forms.MoveWide.Movn.raiseKinds_ok :
    Forms.MoveWide.Movn.data.AllProgs
      (·.Raises Forms.MoveWide.Movn.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
