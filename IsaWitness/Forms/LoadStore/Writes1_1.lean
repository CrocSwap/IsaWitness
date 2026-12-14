module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Rprfm.writes_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.Writes Forms.LoadStore.Rprfm.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDEORB.writes_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDEORB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrhImmPost.writes_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.StrhImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshImmPost.writes_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrshImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpPre.writes_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.Writes Forms.LoadStore.LdpPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXP.writes_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.writes_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMAXH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.writes_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMINB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDLARB.writes_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDLARB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWPB.writes_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.SWPB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLURB.writes_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLURB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrhImmU.writes_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrhImmU.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
