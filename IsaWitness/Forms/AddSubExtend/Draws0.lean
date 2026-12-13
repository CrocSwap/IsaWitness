module
public import IsaWitness.Forms.AddSubExtend.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.AddSubExtend.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubExtend.Sub.drawsSafe_ok :
    Forms.AddSubExtend.Sub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Subs.drawsSafe_ok :
    Forms.AddSubExtend.Subs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Adds.drawsSafe_ok :
    Forms.AddSubExtend.Adds.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubExtend.Add.drawsSafe_ok :
    Forms.AddSubExtend.Add.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
