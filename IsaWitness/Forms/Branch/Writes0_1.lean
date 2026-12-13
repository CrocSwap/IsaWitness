module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.TBZ.writes_ok :
    Forms.Branch.TBZ.data.AllProgs (·.Writes Forms.Branch.TBZ.data.writes) := by
  wk_walk

theorem Forms.Branch.GCSB.writes_ok :
    Forms.Branch.GCSB.data.AllProgs (·.Writes Forms.Branch.GCSB.data.writes) := by
  wk_walk

theorem Forms.Branch.BRA.writes_ok :
    Forms.Branch.BRA.data.AllProgs (·.Writes Forms.Branch.BRA.data.writes) := by
  wk_walk

theorem Forms.Branch.BTI.writes_ok :
    Forms.Branch.BTI.data.AllProgs (·.Writes Forms.Branch.BTI.data.writes) := by
  wk_walk

theorem Forms.Branch.BCCond.writes_ok :
    Forms.Branch.BCCond.data.AllProgs (·.Writes Forms.Branch.BCCond.data.writes) := by
  wk_walk

theorem Forms.Branch.DRPS.writes_ok :
    Forms.Branch.DRPS.data.AllProgs (·.Writes Forms.Branch.DRPS.data.writes) := by
  wk_walk

theorem Forms.Branch.BLR.writes_ok :
    Forms.Branch.BLR.data.AllProgs (·.Writes Forms.Branch.BLR.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
