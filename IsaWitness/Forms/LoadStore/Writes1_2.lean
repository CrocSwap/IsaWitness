module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.LoadStore.Table1`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Stur.writes_ok :
    Forms.LoadStore.Stur.data.AllProgs (·.Writes Forms.LoadStore.Stur.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldur.writes_ok :
    Forms.LoadStore.Ldur.data.AllProgs (·.Writes Forms.LoadStore.Ldur.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSETB.writes_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSETB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtr.writes_ok :
    Forms.LoadStore.Ldtr.data.AllProgs (·.Writes Forms.LoadStore.Ldtr.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.writes_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpPost.writes_ok :
    Forms.LoadStore.LdpPost.data.AllProgs (·.Writes Forms.LoadStore.LdpPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrbImmPre.writes_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.Writes Forms.LoadStore.LdrbImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLR.writes_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrswImmU.writes_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrswImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.writes_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrswImmPre.writes_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs
      (·.Writes Forms.LoadStore.LdrswImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrReg.writes_ok :
    Forms.LoadStore.StrReg.data.AllProgs (·.Writes Forms.LoadStore.StrReg.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
