module
public import IsaWitness.Forms.SimdFpOrdered.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdFpOrdered.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpOrdered.Stlur.drawsSafe_ok :
    Forms.SimdFpOrdered.Stlur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpOrdered.Ldapur.drawsSafe_ok :
    Forms.SimdFpOrdered.Ldapur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
