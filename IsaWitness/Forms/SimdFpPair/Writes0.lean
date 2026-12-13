module
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdFpPair.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpPair.StpPost.writes_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.Writes Forms.SimdFpPair.StpPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.LdpPost.writes_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.Writes Forms.SimdFpPair.LdpPost.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.LdpOffset.writes_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.Writes Forms.SimdFpPair.LdpOffset.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.StpPre.writes_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.Writes Forms.SimdFpPair.StpPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.LdpPre.writes_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.Writes Forms.SimdFpPair.LdpPre.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.Stnp.writes_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.Writes Forms.SimdFpPair.Stnp.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.StpOffset.writes_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.Writes Forms.SimdFpPair.StpOffset.data.writes) := by
  wk_walk

theorem Forms.SimdFpPair.Ldnp.writes_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.Writes Forms.SimdFpPair.Ldnp.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
