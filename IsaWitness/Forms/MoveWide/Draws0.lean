module
public import IsaWitness.Forms.MoveWide.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.MoveWide.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MoveWide.Movz.drawsSafe_ok :
    Forms.MoveWide.Movz.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MoveWide.Movk.drawsSafe_ok :
    Forms.MoveWide.Movk.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MoveWide.Movn.drawsSafe_ok :
    Forms.MoveWide.Movn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
