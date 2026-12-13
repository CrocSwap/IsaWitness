module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.StrImmU.writes_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.Writes Forms.LoadStore.StrImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.writes_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMINH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbImmPost.writes_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrsbImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrbImmU.writes_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrbImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpOffset.writes_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.Writes Forms.LoadStore.LdpOffset.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.writes_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrswLit.writes_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.Writes Forms.LoadStore.LdrswLit.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbReg.writes_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.Writes Forms.LoadStore.LdrsbReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Sttr.writes_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.Writes Forms.LoadStore.Sttr.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.CASH.writes_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.CASH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StpPre.writes_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.Writes Forms.LoadStore.StpPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDARH.writes_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDARH.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
