module
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.IntegerPac.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.IntegerPac.Pacga.drawsSafe_ok :
    Forms.IntegerPac.Pacga.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacib.drawsSafe_ok :
    Forms.IntegerPac.Pacib.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Xpac.drawsSafe_ok :
    Forms.IntegerPac.Xpac.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autia.drawsSafe_ok :
    Forms.IntegerPac.Autia.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacda.drawsSafe_ok :
    Forms.IntegerPac.Pacda.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autda.drawsSafe_ok :
    Forms.IntegerPac.Autda.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autdb.drawsSafe_ok :
    Forms.IntegerPac.Autdb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacia.drawsSafe_ok :
    Forms.IntegerPac.Pacia.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Pacdb.drawsSafe_ok :
    Forms.IntegerPac.Pacdb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.IntegerPac.Autib.drawsSafe_ok :
    Forms.IntegerPac.Autib.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
