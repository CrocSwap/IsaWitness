module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.TBZ.drawsSafe_ok :
    Forms.Branch.TBZ.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.GCSB.drawsSafe_ok :
    Forms.Branch.GCSB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BRA.drawsSafe_ok :
    Forms.Branch.BRA.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BTI.drawsSafe_ok :
    Forms.Branch.BTI.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BCCond.drawsSafe_ok :
    Forms.Branch.BCCond.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.DRPS.drawsSafe_ok :
    Forms.Branch.DRPS.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BLR.drawsSafe_ok :
    Forms.Branch.BLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
