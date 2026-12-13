module
public import IsaWitness.Forms.AddSubImm.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.AddSubImm.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.AddSubImm.Sub.drawsSafe_ok :
    Forms.AddSubImm.Sub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Add.drawsSafe_ok :
    Forms.AddSubImm.Add.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Adds.drawsSafe_ok :
    Forms.AddSubImm.Adds.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.AddSubImm.Subs.drawsSafe_ok :
    Forms.AddSubImm.Subs.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
