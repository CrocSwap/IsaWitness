module
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Reversal.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Reversal.Rev32.raiseKinds_ok :
    Forms.Reversal.Rev32.data.AllProgs
      (·.Raises Forms.Reversal.Rev32.data.raiseKinds) := by
  rk_walk

theorem Forms.Reversal.Rev32.raises_ok :
    Forms.Reversal.Rev32.data.raises = false →
      Forms.Reversal.Rev32.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Reversal.Rev16.raiseKinds_ok :
    Forms.Reversal.Rev16.data.AllProgs
      (·.Raises Forms.Reversal.Rev16.data.raiseKinds) := by
  rk_walk

theorem Forms.Reversal.Rbit.raiseKinds_ok :
    Forms.Reversal.Rbit.data.AllProgs
      (·.Raises Forms.Reversal.Rbit.data.raiseKinds) := by
  rk_walk

theorem Forms.Reversal.Rbit.raises_ok :
    Forms.Reversal.Rbit.data.raises = false →
      Forms.Reversal.Rbit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.Reversal.Rev.raiseKinds_ok :
    Forms.Reversal.Rev.data.AllProgs
      (·.Raises Forms.Reversal.Rev.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
