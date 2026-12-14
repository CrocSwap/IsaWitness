module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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
