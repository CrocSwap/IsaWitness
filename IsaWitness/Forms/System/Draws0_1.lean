module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Sevl.drawsSafe_ok :
    Forms.System.Sevl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Tsb.drawsSafe_ok :
    Forms.System.Tsb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Smc.drawsSafe_ok :
    Forms.System.Smc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Hlt.drawsSafe_ok :
    Forms.System.Hlt.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Yield.drawsSafe_ok :
    Forms.System.Yield.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Autia.drawsSafe_ok :
    Forms.System.Autia.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Svc.drawsSafe_ok :
    Forms.System.Svc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Sb.drawsSafe_ok :
    Forms.System.Sb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Wfi.drawsSafe_ok :
    Forms.System.Wfi.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Chkfeat.drawsSafe_ok :
    Forms.System.Chkfeat.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Hint.drawsSafe_ok :
    Forms.System.Hint.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Nop.drawsSafe_ok :
    Forms.System.Nop.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
