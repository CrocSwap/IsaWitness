module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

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
