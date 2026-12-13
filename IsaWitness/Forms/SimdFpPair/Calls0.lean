module
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdFpPair.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpPair.StpPost.calls_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs (·.Calls Forms.SimdFpPair.StpPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.LdpPost.calls_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs (·.Calls Forms.SimdFpPair.LdpPost.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.LdpOffset.calls_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs (·.Calls Forms.SimdFpPair.LdpOffset.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.StpPre.calls_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs (·.Calls Forms.SimdFpPair.StpPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.LdpPre.calls_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs (·.Calls Forms.SimdFpPair.LdpPre.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.Stnp.calls_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs (·.Calls Forms.SimdFpPair.Stnp.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.StpOffset.calls_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs (·.Calls Forms.SimdFpPair.StpOffset.data.calls) := by
  ck_walk

theorem Forms.SimdFpPair.Ldnp.calls_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs (·.Calls Forms.SimdFpPair.Ldnp.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
