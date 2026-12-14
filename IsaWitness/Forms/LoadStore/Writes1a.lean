module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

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


theorem Forms.LoadStore.Rprfm.writes_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.Writes Forms.LoadStore.Rprfm.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDEORB.writes_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDEORB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrhImmPost.writes_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.StrhImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshImmPost.writes_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrshImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpPre.writes_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.Writes Forms.LoadStore.LdpPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXP.writes_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.writes_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMAXH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.writes_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMINB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDLARB.writes_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDLARB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWPB.writes_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.SWPB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLURB.writes_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLURB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrhImmU.writes_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrhImmU.data.writes) := by
  wk_walk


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

end
end IsaWitness.Forms.Impl
