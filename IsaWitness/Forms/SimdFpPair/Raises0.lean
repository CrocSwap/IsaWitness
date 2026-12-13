module
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.SimdFpPair.Table0`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdFpPair.StpPost.raiseKinds_ok :
    Forms.SimdFpPair.StpPost.data.AllProgs
      (·.Raises Forms.SimdFpPair.StpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.LdpPost.raiseKinds_ok :
    Forms.SimdFpPair.LdpPost.data.AllProgs
      (·.Raises Forms.SimdFpPair.LdpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.LdpOffset.raiseKinds_ok :
    Forms.SimdFpPair.LdpOffset.data.AllProgs
      (·.Raises Forms.SimdFpPair.LdpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.StpPre.raiseKinds_ok :
    Forms.SimdFpPair.StpPre.data.AllProgs
      (·.Raises Forms.SimdFpPair.StpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.LdpPre.raiseKinds_ok :
    Forms.SimdFpPair.LdpPre.data.AllProgs
      (·.Raises Forms.SimdFpPair.LdpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.Stnp.raiseKinds_ok :
    Forms.SimdFpPair.Stnp.data.AllProgs
      (·.Raises Forms.SimdFpPair.Stnp.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.StpOffset.raiseKinds_ok :
    Forms.SimdFpPair.StpOffset.data.AllProgs
      (·.Raises Forms.SimdFpPair.StpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.SimdFpPair.Ldnp.raiseKinds_ok :
    Forms.SimdFpPair.Ldnp.data.AllProgs
      (·.Raises Forms.SimdFpPair.Ldnp.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
