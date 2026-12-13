module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ordered.STLURH.writes_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLURH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrReg.writes_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.Writes Forms.LoadStore.LdrReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrhImmPost.writes_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrhImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.writes_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLRB.writes_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbImmU.writes_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.Writes Forms.LoadStore.StrbImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldnp.writes_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.Writes Forms.LoadStore.Ldnp.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.writes_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDCLRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.writes_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMINH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrImmPre.writes_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.Writes Forms.LoadStore.LdrImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrImmPost.writes_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.Writes Forms.LoadStore.LdrImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.writes_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXRH.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
