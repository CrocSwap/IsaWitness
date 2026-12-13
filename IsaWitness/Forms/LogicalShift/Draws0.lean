module
public import IsaWitness.Forms.LogicalShift.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LogicalShift.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalShift.Orn.drawsSafe_ok :
    Forms.LogicalShift.Orn.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Eon.drawsSafe_ok :
    Forms.LogicalShift.Eon.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Ands.drawsSafe_ok :
    Forms.LogicalShift.Ands.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Bics.drawsSafe_ok :
    Forms.LogicalShift.Bics.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Bic.drawsSafe_ok :
    Forms.LogicalShift.Bic.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.And.drawsSafe_ok :
    Forms.LogicalShift.And.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Eor.drawsSafe_ok :
    Forms.LogicalShift.Eor.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalShift.Orr.drawsSafe_ok :
    Forms.LogicalShift.Orr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
