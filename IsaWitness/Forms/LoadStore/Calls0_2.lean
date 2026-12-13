module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPR.calls_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.CAS.calls_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.Calls Forms.LoadStore.Atomic.CAS.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDARB.calls_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDARB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldurh.calls_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.Calls Forms.LoadStore.Ldurh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDADDB.calls_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDADDB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSET.calls_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSET.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDLAR.calls_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDLAR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhImmU.calls_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.Calls Forms.LoadStore.StrhImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StpPost.calls_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.Calls Forms.LoadStore.StpPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.calls_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURSW.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbImmU.calls_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrsbImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshImmU.calls_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrshImmU.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
