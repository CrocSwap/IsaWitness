module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Rprfm.calls_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.Calls Forms.LoadStore.Rprfm.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDEORB.calls_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDEORB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhImmPost.calls_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs (·.Calls Forms.LoadStore.StrhImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshImmPost.calls_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Calls Forms.LoadStore.LdrshImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpPre.calls_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.Calls Forms.LoadStore.LdpPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXP.calls_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.calls_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMAXH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMINB.calls_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMINB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDLARB.calls_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDLARB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWPB.calls_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWPB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLURB.calls_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLURB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhImmU.calls_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrhImmU.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
