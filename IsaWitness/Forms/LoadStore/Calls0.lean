module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LoadStore.Ldtrsb.calls_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.Calls Forms.LoadStore.Ldtrsb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.calls_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMAXH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.PrfmImm.calls_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.Calls Forms.LoadStore.PrfmImm.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldurb.calls_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.Calls Forms.LoadStore.Ldurb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.St64bv.calls_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.Calls Forms.LoadStore.St64bv.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbImmPost.calls_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs (·.Calls Forms.LoadStore.StrbImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Stnp.calls_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.Calls Forms.LoadStore.Stnp.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldursb.calls_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.Calls Forms.LoadStore.Ldursb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAR.calls_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXP.calls_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPRH.calls_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXRH.calls_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrImmU.calls_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.Calls Forms.LoadStore.StrImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMINH.calls_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMINH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbImmPost.calls_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Calls Forms.LoadStore.LdrsbImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbImmU.calls_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrbImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpOffset.calls_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.Calls Forms.LoadStore.LdpOffset.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXRB.calls_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswLit.calls_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.Calls Forms.LoadStore.LdrswLit.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbReg.calls_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.Calls Forms.LoadStore.LdrsbReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sttr.calls_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.Calls Forms.LoadStore.Sttr.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.CASH.calls_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs (·.Calls Forms.LoadStore.Atomic.CASH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StpPre.calls_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.Calls Forms.LoadStore.StpPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDARH.calls_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDARH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPR.calls_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.CAS.calls_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.Calls Forms.LoadStore.Atomic.CAS.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDARB.calls_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDARB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldurh.calls_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.Calls Forms.LoadStore.Ldurh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDADDB.calls_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDADDB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSET.calls_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSET.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDLAR.calls_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDLAR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrhImmU.calls_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.Calls Forms.LoadStore.StrhImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StpPost.calls_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.Calls Forms.LoadStore.StpPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.calls_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURSW.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrsbImmU.calls_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrsbImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshImmU.calls_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.Calls Forms.LoadStore.LdrshImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLURH.calls_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLURH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrReg.calls_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.Calls Forms.LoadStore.LdrReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrhImmPost.calls_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs (·.Calls Forms.LoadStore.LdrhImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.calls_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLRB.calls_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbImmU.calls_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.Calls Forms.LoadStore.StrbImmU.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldnp.calls_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.Calls Forms.LoadStore.Ldnp.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDCLRH.calls_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDCLRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMINH.calls_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMINH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrImmPre.calls_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrImmPost.calls_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.Calls Forms.LoadStore.LdrImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXRH.calls_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldursw.calls_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.Calls Forms.LoadStore.Ldursw.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StpOffset.calls_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.Calls Forms.LoadStore.StpOffset.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Prfum.calls_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.Calls Forms.LoadStore.Prfum.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMAX.calls_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMAX.data.calls) := by
  ck_walk

theorem Forms.LoadStore.PrfmLit.calls_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.Calls Forms.LoadStore.PrfmLit.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPUR.calls_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPUR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWP.calls_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXP.calls_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXRH.calls_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXRH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.calls_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMAXB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWPP.calls_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWPP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDXR.calls_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDXR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDADDH.calls_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDADDH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshImmPre.calls_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs (·.Calls Forms.LoadStore.LdrshImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXRB.calls_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrb.calls_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.Calls Forms.LoadStore.Ldtrb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrbImmPre.calls_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.Calls Forms.LoadStore.StrbImmPre.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSETH.calls_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSETH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.LDAXR.calls_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.LDAXR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.STLR_WB.calls_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.STLR_WB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMAX.calls_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMAX.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrshReg.calls_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.Calls Forms.LoadStore.LdrshReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMIN.calls_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMIN.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrLit.calls_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.Calls Forms.LoadStore.LdrLit.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDEORH.calls_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDEORH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sturh.calls_ok :
    Forms.LoadStore.Sturh.data.AllProgs (·.Calls Forms.LoadStore.Sturh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrswReg.calls_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.Calls Forms.LoadStore.LdrswReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrh.calls_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.Calls Forms.LoadStore.Ldtrh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDLARH.calls_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDLARH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXRB.calls_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXRB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Sturb.calls_ok :
    Forms.LoadStore.Sturb.data.AllProgs (·.Calls Forms.LoadStore.Sturb.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdrbReg.calls_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.Calls Forms.LoadStore.LdrbReg.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXP.calls_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXP.data.calls) := by
  ck_walk

theorem Forms.LoadStore.LdpswOffset.calls_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs (·.Calls Forms.LoadStore.LdpswOffset.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.calls_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPR_WB.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STLXR.calls_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STLXR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ordered.LDAPURSH.calls_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Calls Forms.LoadStore.Ordered.LDAPURSH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Exclusive.STXR.calls_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Calls Forms.LoadStore.Exclusive.STXR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.SWPH.calls_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs (·.Calls Forms.LoadStore.Atomic.SWPH.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDEOR.calls_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDEOR.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldtrsh.calls_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.Calls Forms.LoadStore.Ldtrsh.data.calls) := by
  ck_walk

theorem Forms.LoadStore.StrImmPost.calls_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.Calls Forms.LoadStore.StrImmPost.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDUMIN.calls_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDUMIN.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Ldra.calls_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.Calls Forms.LoadStore.Ldra.data.calls) := by
  ck_walk

theorem Forms.LoadStore.Atomic.LDSMINB.calls_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Calls Forms.LoadStore.Atomic.LDSMINB.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
