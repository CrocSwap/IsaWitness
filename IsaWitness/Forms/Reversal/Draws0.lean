module
public import IsaWitness.Forms.Reversal.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Reversal.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Reversal.Rev32.drawsSafe_ok :
    Forms.Reversal.Rev32.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rev16.drawsSafe_ok :
    Forms.Reversal.Rev16.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rbit.drawsSafe_ok :
    Forms.Reversal.Rbit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Reversal.Rev.drawsSafe_ok :
    Forms.Reversal.Rev.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
