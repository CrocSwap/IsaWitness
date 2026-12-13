module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.System.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Sevl.raiseKinds_ok :
    Forms.System.Sevl.data.AllProgs
      (·.Raises Forms.System.Sevl.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Sevl.raises_ok :
    Forms.System.Sevl.data.raises = false →
      Forms.System.Sevl.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Tsb.raiseKinds_ok :
    Forms.System.Tsb.data.AllProgs
      (·.Raises Forms.System.Tsb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Smc.raiseKinds_ok :
    Forms.System.Smc.data.AllProgs
      (·.Raises Forms.System.Smc.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Hlt.raiseKinds_ok :
    Forms.System.Hlt.data.AllProgs
      (·.Raises Forms.System.Hlt.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Yield.raiseKinds_ok :
    Forms.System.Yield.data.AllProgs
      (·.Raises Forms.System.Yield.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Yield.raises_ok :
    Forms.System.Yield.data.raises = false →
      Forms.System.Yield.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Autia.raiseKinds_ok :
    Forms.System.Autia.data.AllProgs
      (·.Raises Forms.System.Autia.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Svc.raiseKinds_ok :
    Forms.System.Svc.data.AllProgs
      (·.Raises Forms.System.Svc.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Svc.raises_ok :
    Forms.System.Svc.data.raises = false →
      Forms.System.Svc.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Sb.raiseKinds_ok :
    Forms.System.Sb.data.AllProgs
      (·.Raises Forms.System.Sb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Wfi.raiseKinds_ok :
    Forms.System.Wfi.data.AllProgs
      (·.Raises Forms.System.Wfi.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Wfi.raises_ok :
    Forms.System.Wfi.data.raises = false →
      Forms.System.Wfi.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Chkfeat.raiseKinds_ok :
    Forms.System.Chkfeat.data.AllProgs
      (·.Raises Forms.System.Chkfeat.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Hint.raiseKinds_ok :
    Forms.System.Hint.data.AllProgs
      (·.Raises Forms.System.Hint.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Nop.raiseKinds_ok :
    Forms.System.Nop.data.AllProgs
      (·.Raises Forms.System.Nop.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Nop.raises_ok :
    Forms.System.Nop.data.raises = false →
      Forms.System.Nop.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
