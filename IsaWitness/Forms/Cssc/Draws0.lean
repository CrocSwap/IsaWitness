module
public import IsaWitness.Forms.Cssc.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Cssc.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Cssc.Umin.drawsSafe_ok :
    Forms.Cssc.Umin.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Smax.drawsSafe_ok :
    Forms.Cssc.Smax.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Smin.drawsSafe_ok :
    Forms.Cssc.Smin.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Abs.drawsSafe_ok :
    Forms.Cssc.Abs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Cnt.drawsSafe_ok :
    Forms.Cssc.Cnt.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Ctz.drawsSafe_ok :
    Forms.Cssc.Ctz.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Cssc.Umax.drawsSafe_ok :
    Forms.Cssc.Umax.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
