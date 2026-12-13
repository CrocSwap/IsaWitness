module
public import IsaWitness.Forms.SimdFpImmediate.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdFpImmediate.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpImmediate.Ldur.drawsSafe_ok :
    Forms.SimdFpImmediate.Ldur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.StrPre.drawsSafe_ok :
    Forms.SimdFpImmediate.StrPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.LdrPre.drawsSafe_ok :
    Forms.SimdFpImmediate.LdrPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.LdrPost.drawsSafe_ok :
    Forms.SimdFpImmediate.LdrPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.StrPost.drawsSafe_ok :
    Forms.SimdFpImmediate.StrPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpImmediate.Stur.drawsSafe_ok :
    Forms.SimdFpImmediate.Stur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
