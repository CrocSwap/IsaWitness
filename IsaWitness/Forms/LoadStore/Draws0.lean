module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LoadStore.Ldtrsb.drawsSafe_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.PrfmImm.drawsSafe_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldurb.drawsSafe_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.St64bv.drawsSafe_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbImmPost.drawsSafe_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Stnp.drawsSafe_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldursb.drawsSafe_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPRH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrImmU.drawsSafe_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMINH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbImmU.drawsSafe_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpOffset.drawsSafe_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswLit.drawsSafe_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbReg.drawsSafe_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sttr.drawsSafe_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.CASH.drawsSafe_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StpPre.drawsSafe_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDARH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.CAS.drawsSafe_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDARB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldurh.drawsSafe_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDADDB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSET.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDLAR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhImmU.drawsSafe_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StpPost.drawsSafe_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbImmU.drawsSafe_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshImmU.drawsSafe_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLURH.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrReg.drawsSafe_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLRB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbImmU.drawsSafe_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldnp.drawsSafe_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLRH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMINH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldursw.drawsSafe_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StpOffset.drawsSafe_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Prfum.drawsSafe_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMAX.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.PrfmLit.drawsSafe_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPUR.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWP.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXRH.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWPP.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDADDH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrb.drawsSafe_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbImmPre.drawsSafe_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSETH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLR_WB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMAX.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshReg.drawsSafe_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMIN.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrLit.drawsSafe_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDEORH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sturh.drawsSafe_ok :
    Forms.LoadStore.Sturh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswReg.drawsSafe_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrh.drawsSafe_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDLARH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sturb.drawsSafe_ok :
    Forms.LoadStore.Sturb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbReg.drawsSafe_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpswOffset.drawsSafe_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURSH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STXR.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWPH.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDEOR.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrsh.drawsSafe_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrImmPost.drawsSafe_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMIN.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldra.drawsSafe_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMINB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
