module
public import IsaWitness.Forms.Divide.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Divide.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Divide.Udiv.raiseKinds_ok :
    Forms.Divide.Udiv.data.AllProgs
      (·.Raises Forms.Divide.Udiv.data.raiseKinds) := by
  rk_walk

theorem Forms.Divide.Udiv.raises_ok :
    Forms.Divide.Udiv.data.raises = false →
      Forms.Divide.Udiv.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Divide.Sdiv.raiseKinds_ok :
    Forms.Divide.Sdiv.data.AllProgs
      (·.Raises Forms.Divide.Sdiv.data.raiseKinds) := by
  rk_walk

theorem Forms.Divide.Sdiv.raises_ok :
    Forms.Divide.Sdiv.data.raises = false →
      Forms.Divide.Sdiv.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
