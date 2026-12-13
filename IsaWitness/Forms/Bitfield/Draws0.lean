module
public import IsaWitness.Forms.Bitfield.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.Bitfield.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.Bitfield.Bfm.drawsSafe_ok :
    Forms.Bitfield.Bfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Bitfield.Sbfm.drawsSafe_ok :
    Forms.Bitfield.Sbfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.Bitfield.Ubfm.drawsSafe_ok :
    Forms.Bitfield.Ubfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
