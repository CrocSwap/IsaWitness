module
public import IsaWitness.Forms.LogicalImm.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.LogicalImm.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LogicalImm.Eor.drawsSafe_ok :
    Forms.LogicalImm.Eor.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.And.drawsSafe_ok :
    Forms.LogicalImm.And.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.Orr.drawsSafe_ok :
    Forms.LogicalImm.Orr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LogicalImm.Ands.drawsSafe_ok :
    Forms.LogicalImm.Ands.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
