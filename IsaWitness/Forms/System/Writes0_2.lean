module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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
