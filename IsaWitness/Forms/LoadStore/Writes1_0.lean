module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLLRH.writes_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLLRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.writes_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURSB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.writes_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMAXB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbImmPre.writes_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs
      (·.Writes Forms.LoadStore.LdrsbImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDCLRB.writes_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDCLRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Sttrh.writes_ok :
    Forms.LoadStore.Sttrh.data.AllProgs (·.Writes Forms.LoadStore.Sttrh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrhReg.writes_ok :
    Forms.LoadStore.StrhReg.data.AllProgs (·.Writes Forms.LoadStore.StrhReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrbImmPost.writes_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrbImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.writes_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbReg.writes_ok :
    Forms.LoadStore.StrbReg.data.AllProgs (·.Writes Forms.LoadStore.StrbReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDCLR.writes_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDCLR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLLR.writes_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLLR.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
