module
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Multiply.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Multiply.Madd.raiseKinds_ok :
    Forms.Multiply.Madd.data.AllProgs
      (·.Raises Forms.Multiply.Madd.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Madd.raises_ok :
    Forms.Multiply.Madd.data.raises = false →
      Forms.Multiply.Madd.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Umaddl.raiseKinds_ok :
    Forms.Multiply.Umaddl.data.AllProgs
      (·.Raises Forms.Multiply.Umaddl.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Umaddl.raises_ok :
    Forms.Multiply.Umaddl.data.raises = false →
      Forms.Multiply.Umaddl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Smaddl.raiseKinds_ok :
    Forms.Multiply.Smaddl.data.AllProgs
      (·.Raises Forms.Multiply.Smaddl.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Smaddl.raises_ok :
    Forms.Multiply.Smaddl.data.raises = false →
      Forms.Multiply.Smaddl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Umulh.raiseKinds_ok :
    Forms.Multiply.Umulh.data.AllProgs
      (·.Raises Forms.Multiply.Umulh.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Umulh.raises_ok :
    Forms.Multiply.Umulh.data.raises = false →
      Forms.Multiply.Umulh.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Smulh.raiseKinds_ok :
    Forms.Multiply.Smulh.data.AllProgs
      (·.Raises Forms.Multiply.Smulh.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Smulh.raises_ok :
    Forms.Multiply.Smulh.data.raises = false →
      Forms.Multiply.Smulh.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Multiply.Msub.raiseKinds_ok :
    Forms.Multiply.Msub.data.AllProgs
      (·.Raises Forms.Multiply.Msub.data.raiseKinds) := by
  rk_walk

theorem Forms.Multiply.Msub.raises_ok :
    Forms.Multiply.Msub.data.raises = false →
      Forms.Multiply.Msub.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
