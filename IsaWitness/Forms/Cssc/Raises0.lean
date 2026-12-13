module
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.Cssc.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Cssc.Umin.raiseKinds_ok :
    Forms.Cssc.Umin.data.AllProgs
      (·.Raises Forms.Cssc.Umin.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Smax.raiseKinds_ok :
    Forms.Cssc.Smax.data.AllProgs
      (·.Raises Forms.Cssc.Smax.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Smin.raiseKinds_ok :
    Forms.Cssc.Smin.data.AllProgs
      (·.Raises Forms.Cssc.Smin.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Abs.raiseKinds_ok :
    Forms.Cssc.Abs.data.AllProgs
      (·.Raises Forms.Cssc.Abs.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Cnt.raiseKinds_ok :
    Forms.Cssc.Cnt.data.AllProgs
      (·.Raises Forms.Cssc.Cnt.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Ctz.raiseKinds_ok :
    Forms.Cssc.Ctz.data.AllProgs
      (·.Raises Forms.Cssc.Ctz.data.raiseKinds) := by
  rk_walk

theorem Forms.Cssc.Umax.raiseKinds_ok :
    Forms.Cssc.Umax.data.AllProgs
      (·.Raises Forms.Cssc.Umax.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
