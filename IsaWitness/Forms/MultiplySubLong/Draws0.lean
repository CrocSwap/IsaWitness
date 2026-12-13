module
public import IsaWitness.Forms.MultiplySubLong.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.MultiplySubLong.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.MultiplySubLong.Umsubl.drawsSafe_ok :
    Forms.MultiplySubLong.Umsubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.MultiplySubLong.Smsubl.drawsSafe_ok :
    Forms.MultiplySubLong.Smsubl.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
