module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldursh.writes_ok :
    Forms.LoadStore.Ldursh.data.AllProgs (·.Writes Forms.LoadStore.Ldursh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Sttrb.writes_ok :
    Forms.LoadStore.Sttrb.data.AllProgs (·.Writes Forms.LoadStore.Sttrb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.PrfmReg.writes_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.Writes Forms.LoadStore.PrfmReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrImmPre.writes_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.Writes Forms.LoadStore.StrImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpswPre.writes_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.Writes Forms.LoadStore.LdpswPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrswImmPost.writes_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrswImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtrsw.writes_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.Writes Forms.LoadStore.Ldtrsw.data.writes) := by
  wk_walk

theorem Forms.LoadStore.St64b.writes_ok :
    Forms.LoadStore.St64b.data.AllProgs (·.Writes Forms.LoadStore.St64b.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDADD.writes_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDADD.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLRH.writes_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrhReg.writes_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.Writes Forms.LoadStore.LdrhReg.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
