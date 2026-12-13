module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.LDAPR.writes_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.CAS.writes_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.Writes Forms.LoadStore.Atomic.CAS.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDARB.writes_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDARB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldurh.writes_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.Writes Forms.LoadStore.Ldurh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDADDB.writes_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDADDB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSET.writes_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSET.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDLAR.writes_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDLAR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrhImmU.writes_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.Writes Forms.LoadStore.StrhImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StpPost.writes_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.Writes Forms.LoadStore.StpPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.writes_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURSW.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbImmU.writes_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrsbImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshImmU.writes_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrshImmU.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
