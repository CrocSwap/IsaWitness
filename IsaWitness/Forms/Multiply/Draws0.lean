module
public import IsaWitness.Forms.Multiply.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Multiply.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Multiply.Madd.drawsSafe_ok :
    Forms.Multiply.Madd.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Umaddl.drawsSafe_ok :
    Forms.Multiply.Umaddl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Smaddl.drawsSafe_ok :
    Forms.Multiply.Smaddl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Umulh.drawsSafe_ok :
    Forms.Multiply.Umulh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Smulh.drawsSafe_ok :
    Forms.Multiply.Smulh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Multiply.Msub.drawsSafe_ok :
    Forms.Multiply.Msub.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
