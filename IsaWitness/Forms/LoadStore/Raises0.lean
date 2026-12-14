module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Raises.Table

/-! Coalesced Raises facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LoadStore.Ldtrsb.raiseKinds_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrsb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMAXH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmImm.raiseKinds_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs
      (·.Raises Forms.LoadStore.PrfmImm.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmImm.raises_ok :
    Forms.LoadStore.PrfmImm.data.raises = false →
      Forms.LoadStore.PrfmImm.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldurb.raiseKinds_ok :
    Forms.LoadStore.Ldurb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldurb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.St64bv.raiseKinds_ok :
    Forms.LoadStore.St64bv.data.AllProgs
      (·.Raises Forms.LoadStore.St64bv.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrbImmPost.raiseKinds_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.StrbImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Stnp.raiseKinds_ok :
    Forms.LoadStore.Stnp.data.AllProgs
      (·.Raises Forms.LoadStore.Stnp.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldursb.raiseKinds_ok :
    Forms.LoadStore.Ldursb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldursb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAR.raises_ok :
    Forms.LoadStore.Ordered.LDAR.data.raises = false →
      Forms.LoadStore.Ordered.LDAR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.raises_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.raises = false →
      Forms.LoadStore.Ordered.LDAPRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrImmU.raiseKinds_ok :
    Forms.LoadStore.StrImmU.data.AllProgs
      (·.Raises Forms.LoadStore.StrImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrImmU.raises_ok :
    Forms.LoadStore.StrImmU.data.raises = false →
      Forms.LoadStore.StrImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMINH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmU.raiseKinds_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbImmU.raises_ok :
    Forms.LoadStore.LdrbImmU.data.raises = false →
      Forms.LoadStore.LdrbImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdpOffset.raiseKinds_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs
      (·.Raises Forms.LoadStore.LdpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.raises_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.raises = false →
      Forms.LoadStore.Exclusive.LDXRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrswLit.raiseKinds_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswLit.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswLit.raises_ok :
    Forms.LoadStore.LdrswLit.data.raises = false →
      Forms.LoadStore.LdrswLit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrsbReg.raiseKinds_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sttr.raiseKinds_ok :
    Forms.LoadStore.Sttr.data.AllProgs
      (·.Raises Forms.LoadStore.Sttr.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.CASH.raiseKinds_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.CASH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StpPre.raiseKinds_ok :
    Forms.LoadStore.StpPre.data.AllProgs
      (·.Raises Forms.LoadStore.StpPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDARH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARH.raises_ok :
    Forms.LoadStore.Ordered.LDARH.data.raises = false →
      Forms.LoadStore.Ordered.LDARH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPR.raises_ok :
    Forms.LoadStore.Ordered.LDAPR.data.raises = false →
      Forms.LoadStore.Ordered.LDAPR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.CAS.raiseKinds_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.CAS.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDARB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDARB.raises_ok :
    Forms.LoadStore.Ordered.LDARB.data.raises = false →
      Forms.LoadStore.Ordered.LDARB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldurh.raiseKinds_ok :
    Forms.LoadStore.Ldurh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldurh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDADDB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDADDB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSET.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSET.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLAR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDLAR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLAR.raises_ok :
    Forms.LoadStore.Ordered.LDLAR.data.raises = false →
      Forms.LoadStore.Ordered.LDLAR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrhImmU.raiseKinds_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs
      (·.Raises Forms.LoadStore.StrhImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrhImmU.raises_ok :
    Forms.LoadStore.StrhImmU.data.raises = false →
      Forms.LoadStore.StrhImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StpPost.raiseKinds_ok :
    Forms.LoadStore.StpPost.data.AllProgs
      (·.Raises Forms.LoadStore.StpPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURSW.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.raises_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmU.raiseKinds_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrsbImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrsbImmU.raises_ok :
    Forms.LoadStore.LdrsbImmU.data.raises = false →
      Forms.LoadStore.LdrsbImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmU.raiseKinds_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmU.raises_ok :
    Forms.LoadStore.LdrshImmU.data.raises = false →
      Forms.LoadStore.LdrshImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURH.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLURH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLURH.raises_ok :
    Forms.LoadStore.Ordered.STLURH.data.raises = false →
      Forms.LoadStore.Ordered.STLURH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.LdrReg.raiseKinds_ok :
    Forms.LoadStore.LdrReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrhImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrhImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.raises_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.raises = false →
      Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLRB.raises_ok :
    Forms.LoadStore.Ordered.STLRB.data.raises = false →
      Forms.LoadStore.Ordered.STLRB.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.StrbImmU.raiseKinds_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs
      (·.Raises Forms.LoadStore.StrbImmU.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrbImmU.raises_ok :
    Forms.LoadStore.StrbImmU.data.raises = false →
      Forms.LoadStore.StrbImmU.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ldnp.raiseKinds_ok :
    Forms.LoadStore.Ldnp.data.AllProgs
      (·.Raises Forms.LoadStore.Ldnp.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDCLRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMINH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrImmPost.raiseKinds_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.LdrImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldursw.raiseKinds_ok :
    Forms.LoadStore.Ldursw.data.AllProgs
      (·.Raises Forms.LoadStore.Ldursw.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StpOffset.raiseKinds_ok :
    Forms.LoadStore.StpOffset.data.AllProgs
      (·.Raises Forms.LoadStore.StpOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Prfum.raiseKinds_ok :
    Forms.LoadStore.Prfum.data.AllProgs
      (·.Raises Forms.LoadStore.Prfum.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Prfum.raises_ok :
    Forms.LoadStore.Prfum.data.raises = false →
      Forms.LoadStore.Prfum.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMAX.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmLit.raiseKinds_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs
      (·.Raises Forms.LoadStore.PrfmLit.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.PrfmLit.raises_ok :
    Forms.LoadStore.PrfmLit.data.raises = false →
      Forms.LoadStore.PrfmLit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPUR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.raises_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.raises = false →
      Forms.LoadStore.Ordered.LDAPUR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWP.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXRH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.raises_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.raises = false →
      Forms.LoadStore.Exclusive.LDXRH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMAXB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWPP.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWPP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDXR.raises_ok :
    Forms.LoadStore.Exclusive.LDXR.data.raises = false →
      Forms.LoadStore.Exclusive.LDXR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDADDH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDADDH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshImmPre.raiseKinds_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrb.raiseKinds_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrbImmPre.raiseKinds_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs
      (·.Raises Forms.LoadStore.StrbImmPre.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSETH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSETH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.LDAXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.raises_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.raises = false →
      Forms.LoadStore.Exclusive.LDAXR.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.raiseKinds_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.STLR_WB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMAX.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrshReg.raiseKinds_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrshReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMIN.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrLit.raiseKinds_ok :
    Forms.LoadStore.LdrLit.data.AllProgs
      (·.Raises Forms.LoadStore.LdrLit.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrLit.raises_ok :
    Forms.LoadStore.LdrLit.data.raises = false →
      Forms.LoadStore.LdrLit.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDEORH.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDEORH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sturh.raiseKinds_ok :
    Forms.LoadStore.Sturh.data.AllProgs
      (·.Raises Forms.LoadStore.Sturh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrswReg.raiseKinds_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrswReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrh.raiseKinds_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDLARH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDLARH.raises_ok :
    Forms.LoadStore.Ordered.LDLARH.data.raises = false →
      Forms.LoadStore.Ordered.LDLARH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXRB.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXRB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Sturb.raiseKinds_ok :
    Forms.LoadStore.Sturb.data.AllProgs
      (·.Raises Forms.LoadStore.Sturb.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdrbReg.raiseKinds_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs
      (·.Raises Forms.LoadStore.LdrbReg.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXP.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXP.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.LdpswOffset.raiseKinds_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs
      (·.Raises Forms.LoadStore.LdpswOffset.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPR_WB.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STLXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STLXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSH.raiseKinds_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Raises Forms.LoadStore.Ordered.LDAPURSH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ordered.LDAPURSH.raises_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.raises = false →
      Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs (·.NoRaise) := by
  rk_walk

theorem Forms.LoadStore.Exclusive.STXR.raiseKinds_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Raises Forms.LoadStore.Exclusive.STXR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.SWPH.raiseKinds_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.SWPH.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDEOR.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDEOR.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldtrsh.raiseKinds_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs
      (·.Raises Forms.LoadStore.Ldtrsh.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.StrImmPost.raiseKinds_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs
      (·.Raises Forms.LoadStore.StrImmPost.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDUMIN.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Ldra.raiseKinds_ok :
    Forms.LoadStore.Ldra.data.AllProgs
      (·.Raises Forms.LoadStore.Ldra.data.raiseKinds) := by
  rk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.raiseKinds_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Raises Forms.LoadStore.Atomic.LDSMINB.data.raiseKinds) := by
  rk_walk

end
end IsaWitness.Forms.Impl
