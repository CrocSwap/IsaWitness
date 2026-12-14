module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

end
end IsaWitness.Forms.Impl
