module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LoadStore.Ordered.STLLRH.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLLRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLRH.raises_ok :
    Forms.LoadStore.Ordered.STLLRH.data.raises = false →
      Forms.LoadStore.Ordered.STLLRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURSB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.raises_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMAXB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLRB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sttrh.raiseKinds_ok :
    Forms.LoadStore.Sttrh.data.AllProgs
      (·.Raises Forms.LoadStore.Sttrh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhReg.raiseKinds_ok :
    Forms.LoadStore.StrhReg.data.AllProgs
      (·.Raises Forms.LoadStore.StrhReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.raises_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.raises = false →
      Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrbReg.raiseKinds_ok :
    Forms.LoadStore.StrbReg.data.AllProgs
      (·.Raises Forms.LoadStore.StrbReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLR.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLR.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLLR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLR.raises_ok :
    Forms.LoadStore.Ordered.STLLR.data.raises = false →
      Forms.LoadStore.Ordered.STLLR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Rprfm.raiseKinds_ok :
    Forms.LoadStore.Rprfm.data.AllProgs
      (·.Raises Forms.LoadStore.Rprfm.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Rprfm.raises_ok :
    Forms.LoadStore.Rprfm.data.raises = false →
      Forms.LoadStore.Rprfm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDEORB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDEORB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhImmPost.raiseKinds_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.StrhImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpPre.raiseKinds_ok :
    Forms.LoadStore.LdpPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMAXH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMINB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDLARB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARB.raises_ok :
    Forms.LoadStore.Ordered.LDLARB.data.raises = false →
      Forms.LoadStore.Ordered.LDLARB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWPB.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWPB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLURB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURB.raises_ok :
    Forms.LoadStore.Ordered.STLURB.data.raises = false →
      Forms.LoadStore.Ordered.STLURB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmU.raiseKinds_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmU.raises_ok :
    Forms.LoadStore.LdrhImmU.data.raises = false →
      Forms.LoadStore.LdrhImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Stur.raiseKinds_ok :
    Forms.LoadStore.Stur.data.AllProgs
      (·.Raises Forms.LoadStore.Stur.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldur.raiseKinds_ok :
    Forms.LoadStore.Ldur.data.AllProgs
      (·.Raises Forms.LoadStore.Ldur.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSETB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSETB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtr.raiseKinds_ok :
    Forms.LoadStore.Ldtr.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtr.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.raises_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdpPost.raiseKinds_ok :
    Forms.LoadStore.LdpPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLR.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLR.raises_ok :
    Forms.LoadStore.Ordered.STLR.data.raises = false →
      Forms.LoadStore.Ordered.STLR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmU.raiseKinds_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmU.raises_ok :
    Forms.LoadStore.LdrswImmU.data.raises = false →
      Forms.LoadStore.LdrswImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.raises_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.raises = false →
      Forms.LoadStore.Ordered.LDAPRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrReg.raiseKinds_ok :
    Forms.LoadStore.StrReg.data.AllProgs
      (·.Raises Forms.LoadStore.StrReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSETP.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSETP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ld64b.raiseKinds_ok :
    Forms.LoadStore.Ld64b.data.AllProgs
      (·.Raises Forms.LoadStore.Ld64b.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmU.raiseKinds_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmU.raises_ok :
    Forms.LoadStore.LdrImmU.data.raises = false →
      Forms.LoadStore.LdrImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.raises_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.CASB.raiseKinds_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.CASB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhImmPre.raiseKinds_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.StrhImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.St64bv0.raiseKinds_ok :
    Forms.LoadStore.St64bv0.data.AllProgs
      (·.Raises Forms.LoadStore.St64bv0.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLRP.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLRP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpswPost.raiseKinds_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdpswPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLUR.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLUR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLUR.raises_ok :
    Forms.LoadStore.Ordered.STLUR.data.raises = false →
      Forms.LoadStore.Ordered.STLUR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLRB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLLRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLLRB.raises_ok :
    Forms.LoadStore.Ordered.STLLRB.data.raises = false →
      Forms.LoadStore.Ordered.STLLRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldursh.raiseKinds_ok :
    Forms.LoadStore.Ldursh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldursh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sttrb.raiseKinds_ok :
    Forms.LoadStore.Sttrb.data.AllProgs
      (·.Raises Forms.LoadStore.Sttrb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmReg.raiseKinds_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs
      (·.Raises Forms.LoadStore.PrfmReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmReg.raises_ok :
    Forms.LoadStore.PrfmReg.data.raises = false →
      Forms.LoadStore.PrfmReg.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrImmPre.raiseKinds_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.StrImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpswPre.raiseKinds_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdpswPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrsw.raiseKinds_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrsw.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.St64b.raiseKinds_ok :
    Forms.LoadStore.St64b.data.AllProgs
      (·.Raises Forms.LoadStore.St64b.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDADD.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDADD.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRH.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRH.raises_ok :
    Forms.LoadStore.Ordered.STLRH.data.raises = false →
      Forms.LoadStore.Ordered.STLRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrhReg.raiseKinds_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhReg.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
