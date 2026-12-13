module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.System.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.System.PacibHint.drawsSafe_ok :
    Forms.System.PacibHint.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Autib.drawsSafe_ok :
    Forms.System.Autib.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Wfe.drawsSafe_ok :
    Forms.System.Wfe.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Sev.drawsSafe_ok :
    Forms.System.Sev.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Udf.drawsSafe_ok :
    Forms.System.Udf.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Psb.drawsSafe_ok :
    Forms.System.Psb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Brk.drawsSafe_ok :
    Forms.System.Brk.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Isb.drawsSafe_ok :
    Forms.System.Isb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.PaciaHint.drawsSafe_ok :
    Forms.System.PaciaHint.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Hvc.drawsSafe_ok :
    Forms.System.Hvc.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Esb.drawsSafe_ok :
    Forms.System.Esb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.System.Dgh.drawsSafe_ok :
    Forms.System.Dgh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
