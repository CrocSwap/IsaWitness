module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Raise facts of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_raises.py; D660/D706). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Rprfm.raiseKinds_ok :
    Forms.LoadStore.Rprfm.data.AllProgs
      (·.Raises Forms.LoadStore.Rprfm.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Rprfm.raises_ok :
    Forms.LoadStore.Rprfm.data.raises = false →
      Forms.LoadStore.Rprfm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDEORB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDEORB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhImmPost.raiseKinds_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.StrhImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpPre.raiseKinds_ok :
    Forms.LoadStore.LdpPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMAXH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMINB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDLARB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARB.raises_ok :
    Forms.LoadStore.Ordered.LDLARB.data.raises = false →
      Forms.LoadStore.Ordered.LDLARB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWPB.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWPB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLURB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURB.raises_ok :
    Forms.LoadStore.Ordered.STLURB.data.raises = false →
      Forms.LoadStore.Ordered.STLURB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmU.raiseKinds_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmU.raises_ok :
    Forms.LoadStore.LdrhImmU.data.raises = false →
      Forms.LoadStore.LdrhImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

end
end IsaWitness.Forms.Impl
