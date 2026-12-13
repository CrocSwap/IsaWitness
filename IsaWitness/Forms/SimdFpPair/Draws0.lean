module
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdFpPair.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpPair.StpPost.drawsSafe_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.LdpPost.drawsSafe_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.LdpOffset.drawsSafe_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.StpPre.drawsSafe_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.LdpPre.drawsSafe_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.Stnp.drawsSafe_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.StpOffset.drawsSafe_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdFpPair.Ldnp.drawsSafe_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
