module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursw.writes_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.Writes Forms.LoadStore.Ldursw.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StpOffset.writes_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.Writes Forms.LoadStore.StpOffset.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Prfum.writes_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.Writes Forms.LoadStore.Prfum.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.writes_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMAX.data.writes) := by
  wk_walk

theorem Forms.LoadStore.PrfmLit.writes_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.Writes Forms.LoadStore.PrfmLit.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.writes_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPUR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWP.writes_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.Writes Forms.LoadStore.Atomic.SWP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.writes_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.writes_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.writes_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMAXB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWPP.writes_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.SWPP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXR.writes_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXR.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
