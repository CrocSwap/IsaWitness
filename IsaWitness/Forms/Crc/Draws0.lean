module
public import IsaWitness.Forms.Crc.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Crc.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Crc.Crc32c.drawsSafe_ok :
    Forms.Crc.Crc32c.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Crc.Crc32.drawsSafe_ok :
    Forms.Crc.Crc32.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
