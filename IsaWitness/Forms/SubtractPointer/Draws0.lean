module
public import IsaWitness.Forms.SubtractPointer.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SubtractPointer.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SubtractPointer.Subps.drawsSafe_ok :
    Forms.SubtractPointer.Subps.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SubtractPointer.Subp.drawsSafe_ok :
    Forms.SubtractPointer.Subp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
