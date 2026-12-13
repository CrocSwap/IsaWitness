module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.System.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.PacibHint.raiseKinds_ok :
    Forms.System.PacibHint.data.AllProgs
      (·.Raises Forms.System.PacibHint.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Autib.raiseKinds_ok :
    Forms.System.Autib.data.AllProgs
      (·.Raises Forms.System.Autib.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Wfe.raiseKinds_ok :
    Forms.System.Wfe.data.AllProgs
      (·.Raises Forms.System.Wfe.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Wfe.raises_ok :
    Forms.System.Wfe.data.raises = false →
      Forms.System.Wfe.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Sev.raiseKinds_ok :
    Forms.System.Sev.data.AllProgs
      (·.Raises Forms.System.Sev.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Sev.raises_ok :
    Forms.System.Sev.data.raises = false →
      Forms.System.Sev.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Udf.raiseKinds_ok :
    Forms.System.Udf.data.AllProgs
      (·.Raises Forms.System.Udf.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Psb.raiseKinds_ok :
    Forms.System.Psb.data.AllProgs
      (·.Raises Forms.System.Psb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Brk.raiseKinds_ok :
    Forms.System.Brk.data.AllProgs
      (·.Raises Forms.System.Brk.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Brk.raises_ok :
    Forms.System.Brk.data.raises = false →
      Forms.System.Brk.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.Isb.raiseKinds_ok :
    Forms.System.Isb.data.AllProgs
      (·.Raises Forms.System.Isb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Isb.raises_ok :
    Forms.System.Isb.data.raises = false →
      Forms.System.Isb.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.System.PaciaHint.raiseKinds_ok :
    Forms.System.PaciaHint.data.AllProgs
      (·.Raises Forms.System.PaciaHint.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Hvc.raiseKinds_ok :
    Forms.System.Hvc.data.AllProgs
      (·.Raises Forms.System.Hvc.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Esb.raiseKinds_ok :
    Forms.System.Esb.data.AllProgs
      (·.Raises Forms.System.Esb.data.raiseKinds) := by
  rk_walk

theorem Forms.System.Dgh.raiseKinds_ok :
    Forms.System.Dgh.data.AllProgs
      (·.Raises Forms.System.Dgh.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
