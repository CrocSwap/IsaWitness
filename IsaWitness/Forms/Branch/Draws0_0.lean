module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Branch.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Branch.B.drawsSafe_ok :
    Forms.Branch.B.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.ERETA.drawsSafe_ok :
    Forms.Branch.ERETA.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.RETA.drawsSafe_ok :
    Forms.Branch.RETA.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BL.drawsSafe_ok :
    Forms.Branch.BL.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BLRA.drawsSafe_ok :
    Forms.Branch.BLRA.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.TBNZ.drawsSafe_ok :
    Forms.Branch.TBNZ.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.CBNZ.drawsSafe_ok :
    Forms.Branch.CBNZ.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.ERET.drawsSafe_ok :
    Forms.Branch.ERET.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BR.drawsSafe_ok :
    Forms.Branch.BR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.CBZ.drawsSafe_ok :
    Forms.Branch.CBZ.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.BCond.drawsSafe_ok :
    Forms.Branch.BCond.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Branch.RET.drawsSafe_ok :
    Forms.Branch.RET.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
