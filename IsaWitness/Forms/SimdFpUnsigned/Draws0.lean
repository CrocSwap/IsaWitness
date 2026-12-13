module
public import IsaWitness.Forms.SimdFpUnsigned.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdFpUnsigned.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpUnsigned.Ldr.drawsSafe_ok :
    Forms.SimdFpUnsigned.Ldr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpUnsigned.Str.drawsSafe_ok :
    Forms.SimdFpUnsigned.Str.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
