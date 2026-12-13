module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldtrsb.writes_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.Writes Forms.LoadStore.Ldtrsb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.writes_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMAXH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.PrfmImm.writes_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.Writes Forms.LoadStore.PrfmImm.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldurb.writes_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.Writes Forms.LoadStore.Ldurb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.St64bv.writes_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.Writes Forms.LoadStore.St64bv.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbImmPost.writes_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.StrbImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Stnp.writes_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.Writes Forms.LoadStore.Stnp.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldursb.writes_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.Writes Forms.LoadStore.Ldursb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAR.writes_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXP.writes_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.writes_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STXRH.writes_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STXRH.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
