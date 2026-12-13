module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDADDH.writes_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDADDH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshImmPre.writes_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs
      (·.Writes Forms.LoadStore.LdrshImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.writes_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtrb.writes_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.Writes Forms.LoadStore.Ldtrb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbImmPre.writes_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.Writes Forms.LoadStore.StrbImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSETH.writes_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSETH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.writes_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.writes_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLR_WB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.writes_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMAX.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshReg.writes_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.Writes Forms.LoadStore.LdrshReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.writes_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMIN.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrLit.writes_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.Writes Forms.LoadStore.LdrLit.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
