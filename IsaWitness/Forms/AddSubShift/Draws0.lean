module
public import IsaWitness.Forms.AddSubShift.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.AddSubShift.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubShift.Add.drawsSafe_ok :
    Forms.AddSubShift.Add.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Adds.drawsSafe_ok :
    Forms.AddSubShift.Adds.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Sub.drawsSafe_ok :
    Forms.AddSubShift.Sub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubShift.Subs.drawsSafe_ok :
    Forms.AddSubShift.Subs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
