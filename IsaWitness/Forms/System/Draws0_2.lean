module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.Csdb.drawsSafe_ok :
    Forms.System.Csdb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Clrbhb.drawsSafe_ok :
    Forms.System.Clrbhb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Dsb.drawsSafe_ok :
    Forms.System.Dsb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Dmb.drawsSafe_ok :
    Forms.System.Dmb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.DsbNxs.drawsSafe_ok :
    Forms.System.DsbNxs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.XpacHint.drawsSafe_ok :
    Forms.System.XpacHint.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
