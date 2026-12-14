module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.System.PacibHint.writes_ok :
    Forms.System.PacibHint.data.AllProgs (·.Writes Forms.System.PacibHint.data.writes) := by
  wk_walk

theorem Forms.System.Autib.writes_ok :
    Forms.System.Autib.data.AllProgs (·.Writes Forms.System.Autib.data.writes) := by
  wk_walk

theorem Forms.System.Wfe.writes_ok :
    Forms.System.Wfe.data.AllProgs (·.Writes Forms.System.Wfe.data.writes) := by
  wk_walk

theorem Forms.System.Sev.writes_ok :
    Forms.System.Sev.data.AllProgs (·.Writes Forms.System.Sev.data.writes) := by
  wk_walk

theorem Forms.System.Udf.writes_ok :
    Forms.System.Udf.data.AllProgs (·.Writes Forms.System.Udf.data.writes) := by
  wk_walk

theorem Forms.System.Psb.writes_ok :
    Forms.System.Psb.data.AllProgs (·.Writes Forms.System.Psb.data.writes) := by
  wk_walk

theorem Forms.System.Brk.writes_ok :
    Forms.System.Brk.data.AllProgs (·.Writes Forms.System.Brk.data.writes) := by
  wk_walk

theorem Forms.System.Isb.writes_ok :
    Forms.System.Isb.data.AllProgs (·.Writes Forms.System.Isb.data.writes) := by
  wk_walk

theorem Forms.System.PaciaHint.writes_ok :
    Forms.System.PaciaHint.data.AllProgs (·.Writes Forms.System.PaciaHint.data.writes) := by
  wk_walk

theorem Forms.System.Hvc.writes_ok :
    Forms.System.Hvc.data.AllProgs (·.Writes Forms.System.Hvc.data.writes) := by
  wk_walk

theorem Forms.System.Esb.writes_ok :
    Forms.System.Esb.data.AllProgs (·.Writes Forms.System.Esb.data.writes) := by
  wk_walk

theorem Forms.System.Dgh.writes_ok :
    Forms.System.Dgh.data.AllProgs (·.Writes Forms.System.Dgh.data.writes) := by
  wk_walk


theorem Forms.System.Sevl.writes_ok :
    Forms.System.Sevl.data.AllProgs (·.Writes Forms.System.Sevl.data.writes) := by
  wk_walk

theorem Forms.System.Tsb.writes_ok :
    Forms.System.Tsb.data.AllProgs (·.Writes Forms.System.Tsb.data.writes) := by
  wk_walk

theorem Forms.System.Smc.writes_ok :
    Forms.System.Smc.data.AllProgs (·.Writes Forms.System.Smc.data.writes) := by
  wk_walk

theorem Forms.System.Hlt.writes_ok :
    Forms.System.Hlt.data.AllProgs (·.Writes Forms.System.Hlt.data.writes) := by
  wk_walk

theorem Forms.System.Yield.writes_ok :
    Forms.System.Yield.data.AllProgs (·.Writes Forms.System.Yield.data.writes) := by
  wk_walk

theorem Forms.System.Autia.writes_ok :
    Forms.System.Autia.data.AllProgs (·.Writes Forms.System.Autia.data.writes) := by
  wk_walk

theorem Forms.System.Svc.writes_ok :
    Forms.System.Svc.data.AllProgs (·.Writes Forms.System.Svc.data.writes) := by
  wk_walk

theorem Forms.System.Sb.writes_ok :
    Forms.System.Sb.data.AllProgs (·.Writes Forms.System.Sb.data.writes) := by
  wk_walk

theorem Forms.System.Wfi.writes_ok :
    Forms.System.Wfi.data.AllProgs (·.Writes Forms.System.Wfi.data.writes) := by
  wk_walk

theorem Forms.System.Chkfeat.writes_ok :
    Forms.System.Chkfeat.data.AllProgs (·.Writes Forms.System.Chkfeat.data.writes) := by
  wk_walk

theorem Forms.System.Hint.writes_ok :
    Forms.System.Hint.data.AllProgs (·.Writes Forms.System.Hint.data.writes) := by
  wk_walk

theorem Forms.System.Nop.writes_ok :
    Forms.System.Nop.data.AllProgs (·.Writes Forms.System.Nop.data.writes) := by
  wk_walk


theorem Forms.System.Csdb.writes_ok :
    Forms.System.Csdb.data.AllProgs (·.Writes Forms.System.Csdb.data.writes) := by
  wk_walk

theorem Forms.System.Clrbhb.writes_ok :
    Forms.System.Clrbhb.data.AllProgs (·.Writes Forms.System.Clrbhb.data.writes) := by
  wk_walk

theorem Forms.System.Dsb.writes_ok :
    Forms.System.Dsb.data.AllProgs (·.Writes Forms.System.Dsb.data.writes) := by
  wk_walk

theorem Forms.System.Dmb.writes_ok :
    Forms.System.Dmb.data.AllProgs (·.Writes Forms.System.Dmb.data.writes) := by
  wk_walk

theorem Forms.System.DsbNxs.writes_ok :
    Forms.System.DsbNxs.data.AllProgs (·.Writes Forms.System.DsbNxs.data.writes) := by
  wk_walk

theorem Forms.System.XpacHint.writes_ok :
    Forms.System.XpacHint.data.AllProgs (·.Writes Forms.System.XpacHint.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
