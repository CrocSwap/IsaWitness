module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_writes.py; cycle-design S3 V2). -/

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

end
end IsaWitness.Forms.Impl
