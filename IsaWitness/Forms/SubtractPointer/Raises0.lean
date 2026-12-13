module
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SubtractPointer.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SubtractPointer.Subps.raiseKinds_ok :
    Forms.SubtractPointer.Subps.data.AllProgs
      (·.Raises Forms.SubtractPointer.Subps.data.raiseKinds) := by
  rk_walk

theorem Forms.SubtractPointer.Subp.raiseKinds_ok :
    Forms.SubtractPointer.Subp.data.AllProgs
      (·.Raises Forms.SubtractPointer.Subp.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
