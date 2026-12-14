module
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.IntegerPac.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.IntegerPac.Pacga.writes_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.Writes Forms.IntegerPac.Pacga.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacib.writes_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.Writes Forms.IntegerPac.Pacib.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Xpac.writes_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.Writes Forms.IntegerPac.Xpac.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autia.writes_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.Writes Forms.IntegerPac.Autia.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacda.writes_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.Writes Forms.IntegerPac.Pacda.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autda.writes_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.Writes Forms.IntegerPac.Autda.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autdb.writes_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.Writes Forms.IntegerPac.Autdb.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacia.writes_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.Writes Forms.IntegerPac.Pacia.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Pacdb.writes_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.Writes Forms.IntegerPac.Pacdb.data.writes) := by
  wk_walk

theorem Forms.IntegerPac.Autib.writes_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.Writes Forms.IntegerPac.Autib.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
