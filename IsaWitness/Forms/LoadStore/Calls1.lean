module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LoadStore.Ordered.STLLRH.calls_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLLRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.calls_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURSB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.calls_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMAXB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbImmPre.calls_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrsbImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLRB.calls_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sttrh.calls_ok :
    Forms.LoadStore.Sttrh.data.AllProgs (·.Calls Forms.LoadStore.Sttrh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhReg.calls_ok :
    Forms.LoadStore.StrhReg.data.AllProgs (·.Calls Forms.LoadStore.StrhReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbImmPost.calls_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs (·.Calls Forms.LoadStore.LdrbImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.calls_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbReg.calls_ok :
    Forms.LoadStore.StrbReg.data.AllProgs (·.Calls Forms.LoadStore.StrbReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLR.calls_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLLR.calls_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLLR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Rprfm.calls_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.Calls Forms.LoadStore.Rprfm.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDEORB.calls_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDEORB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhImmPost.calls_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs (·.Calls Forms.LoadStore.StrhImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshImmPost.calls_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Calls Forms.LoadStore.LdrshImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpPre.calls_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.Calls Forms.LoadStore.LdpPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXP.calls_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.calls_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMAXH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMINB.calls_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMINB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDLARB.calls_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDLARB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWPB.calls_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWPB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLURB.calls_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLURB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhImmU.calls_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrhImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Stur.calls_ok :
    Forms.LoadStore.Stur.data.AllProgs (·.Calls Forms.LoadStore.Stur.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldur.calls_ok :
    Forms.LoadStore.Ldur.data.AllProgs (·.Calls Forms.LoadStore.Ldur.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSETB.calls_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSETB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtr.calls_ok :
    Forms.LoadStore.Ldtr.data.AllProgs (·.Calls Forms.LoadStore.Ldtr.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURB.calls_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpPost.calls_ok :
    Forms.LoadStore.LdpPost.data.AllProgs (·.Calls Forms.LoadStore.LdpPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbImmPre.calls_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrbImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLR.calls_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswImmU.calls_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrswImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPRB.calls_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswImmPre.calls_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrswImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrReg.calls_ok :
    Forms.LoadStore.StrReg.data.AllProgs (·.Calls Forms.LoadStore.StrReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSETP.calls_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSETP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ld64b.calls_ok :
    Forms.LoadStore.Ld64b.data.AllProgs (·.Calls Forms.LoadStore.Ld64b.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhImmPre.calls_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrhImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrImmU.calls_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURH.calls_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.CASB.calls_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs (·.Calls Forms.LoadStore.Atomic.CASB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhImmPre.calls_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.Calls Forms.LoadStore.StrhImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.St64bv0.calls_ok :
    Forms.LoadStore.St64bv0.data.AllProgs (·.Calls Forms.LoadStore.St64bv0.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLRP.calls_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLRP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpswPost.calls_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.Calls Forms.LoadStore.LdpswPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLUR.calls_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLUR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLLRB.calls_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLLRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldursh.calls_ok :
    Forms.LoadStore.Ldursh.data.AllProgs (·.Calls Forms.LoadStore.Ldursh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sttrb.calls_ok :
    Forms.LoadStore.Sttrb.data.AllProgs (·.Calls Forms.LoadStore.Sttrb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.PrfmReg.calls_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.Calls Forms.LoadStore.PrfmReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrImmPre.calls_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.Calls Forms.LoadStore.StrImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpswPre.calls_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.Calls Forms.LoadStore.LdpswPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswImmPost.calls_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.Calls Forms.LoadStore.LdrswImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrsw.calls_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.Calls Forms.LoadStore.Ldtrsw.data.calls) := by
  ck_walk

theorem Forms.LoadStore.St64b.calls_ok :
    Forms.LoadStore.St64b.data.AllProgs (·.Calls Forms.LoadStore.St64b.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDADD.calls_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDADD.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLRH.calls_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhReg.calls_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.Calls Forms.LoadStore.LdrhReg.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
