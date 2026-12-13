module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.System.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Csdb.raiseKinds_ok :
    Forms.System.Csdb.data.AllProgs
      (·.Raises Forms.System.Csdb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Csdb.raises_ok :
    Forms.System.Csdb.data.raises = false →
      Forms.System.Csdb.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Clrbhb.raiseKinds_ok :
    Forms.System.Clrbhb.data.AllProgs
      (·.Raises Forms.System.Clrbhb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Dsb.raiseKinds_ok :
    Forms.System.Dsb.data.AllProgs
      (·.Raises Forms.System.Dsb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Dsb.raises_ok :
    Forms.System.Dsb.data.raises = false →
      Forms.System.Dsb.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Dmb.raiseKinds_ok :
    Forms.System.Dmb.data.AllProgs
      (·.Raises Forms.System.Dmb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Dmb.raises_ok :
    Forms.System.Dmb.data.raises = false →
      Forms.System.Dmb.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.DsbNxs.raiseKinds_ok :
    Forms.System.DsbNxs.data.AllProgs
      (·.Raises Forms.System.DsbNxs.data.raiseKinds) := by
  rk_walk

theorem Forms.System.XpacHint.raiseKinds_ok :
    Forms.System.XpacHint.data.AllProgs
      (·.Raises Forms.System.XpacHint.data.raiseKinds) := by
  rk_walk

theorem Forms.System.XpacHint.raises_ok :
    Forms.System.XpacHint.data.raises = false →
      Forms.System.XpacHint.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
