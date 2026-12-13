module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Atomic.LDEORH.writes_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDEORH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Sturh.writes_ok :
    Forms.LoadStore.Sturh.data.AllProgs (·.Writes Forms.LoadStore.Sturh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrswReg.writes_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.Writes Forms.LoadStore.LdrswReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtrh.writes_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.Writes Forms.LoadStore.Ldtrh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDLARH.writes_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDLARH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STXRB.writes_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STXRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Sturb.writes_ok :
    Forms.LoadStore.Sturb.data.AllProgs (·.Writes Forms.LoadStore.Sturb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrbReg.writes_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.Writes Forms.LoadStore.LdrbReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STXP.writes_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpswOffset.writes_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs
      (·.Writes Forms.LoadStore.LdpswOffset.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.writes_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPR_WB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXR.writes_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXR.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
