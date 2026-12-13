module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDSETP.writes_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSETP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ld64b.writes_ok :
    Forms.LoadStore.Ld64b.data.AllProgs (·.Writes Forms.LoadStore.Ld64b.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrhImmPre.writes_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.Writes Forms.LoadStore.LdrhImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrImmU.writes_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.writes_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.CASB.writes_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.CASB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrhImmPre.writes_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.Writes Forms.LoadStore.StrhImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.St64bv0.writes_ok :
    Forms.LoadStore.St64bv0.data.AllProgs (·.Writes Forms.LoadStore.St64bv0.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDCLRP.writes_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDCLRP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpswPost.writes_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.Writes Forms.LoadStore.LdpswPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLUR.writes_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLUR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLLRB.writes_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLLRB.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
