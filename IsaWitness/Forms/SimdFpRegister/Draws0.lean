module
public import IsaWitness.Forms.SimdFpRegister.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdFpRegister.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpRegister.Ldr.drawsSafe_ok :
    Forms.SimdFpRegister.Ldr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpRegister.Str.drawsSafe_ok :
    Forms.SimdFpRegister.Str.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
