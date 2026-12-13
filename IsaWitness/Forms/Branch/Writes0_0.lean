module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.B.writes_ok :
    Forms.Branch.B.data.AllProgs (·.Writes Forms.Branch.B.data.writes) := by
  wk_walk

theorem Forms.Branch.ERETA.writes_ok :
    Forms.Branch.ERETA.data.AllProgs (·.Writes Forms.Branch.ERETA.data.writes) := by
  wk_walk

theorem Forms.Branch.RETA.writes_ok :
    Forms.Branch.RETA.data.AllProgs (·.Writes Forms.Branch.RETA.data.writes) := by
  wk_walk

theorem Forms.Branch.BL.writes_ok :
    Forms.Branch.BL.data.AllProgs (·.Writes Forms.Branch.BL.data.writes) := by
  wk_walk

theorem Forms.Branch.BLRA.writes_ok :
    Forms.Branch.BLRA.data.AllProgs (·.Writes Forms.Branch.BLRA.data.writes) := by
  wk_walk

theorem Forms.Branch.TBNZ.writes_ok :
    Forms.Branch.TBNZ.data.AllProgs (·.Writes Forms.Branch.TBNZ.data.writes) := by
  wk_walk

theorem Forms.Branch.CBNZ.writes_ok :
    Forms.Branch.CBNZ.data.AllProgs (·.Writes Forms.Branch.CBNZ.data.writes) := by
  wk_walk

theorem Forms.Branch.ERET.writes_ok :
    Forms.Branch.ERET.data.AllProgs (·.Writes Forms.Branch.ERET.data.writes) := by
  wk_walk

theorem Forms.Branch.BR.writes_ok :
    Forms.Branch.BR.data.AllProgs (·.Writes Forms.Branch.BR.data.writes) := by
  wk_walk

theorem Forms.Branch.CBZ.writes_ok :
    Forms.Branch.CBZ.data.AllProgs (·.Writes Forms.Branch.CBZ.data.writes) := by
  wk_walk

theorem Forms.Branch.BCond.writes_ok :
    Forms.Branch.BCond.data.AllProgs (·.Writes Forms.Branch.BCond.data.writes) := by
  wk_walk

theorem Forms.Branch.RET.writes_ok :
    Forms.Branch.RET.data.AllProgs (·.Writes Forms.Branch.RET.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
