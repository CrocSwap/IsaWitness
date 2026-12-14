module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.LdrImmPost.writes_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.Writes Forms.LoadStore.LdrImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.writes_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXRH.data.writes) := by
  wk_walk


theorem Forms.LoadStore.Ldursw.writes_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.Writes Forms.LoadStore.Ldursw.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StpOffset.writes_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.Writes Forms.LoadStore.StpOffset.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Prfum.writes_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.Writes Forms.LoadStore.Prfum.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.writes_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMAX.data.writes) := by
  wk_walk

theorem Forms.LoadStore.PrfmLit.writes_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.Writes Forms.LoadStore.PrfmLit.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.writes_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPUR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWP.writes_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.Writes Forms.LoadStore.Atomic.SWP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.writes_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.writes_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.writes_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMAXB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWPP.writes_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.SWPP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXR.writes_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXR.data.writes) := by
  wk_walk


theorem Forms.LoadStore.Atomic.LDADDH.writes_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDADDH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshImmPre.writes_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs
      (·.Writes Forms.LoadStore.LdrshImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.writes_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STLXRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtrb.writes_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.Writes Forms.LoadStore.Ldtrb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbImmPre.writes_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.Writes Forms.LoadStore.StrbImmPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSETH.writes_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSETH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.writes_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.writes_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLR_WB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.writes_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMAX.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshReg.writes_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.Writes Forms.LoadStore.LdrshReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.writes_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMIN.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrLit.writes_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.Writes Forms.LoadStore.LdrLit.data.writes) := by
  wk_walk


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


theorem Forms.LoadStore.Ordered.LDAPURSH.writes_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURSH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STXR.writes_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STXR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.SWPH.writes_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.SWPH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDEOR.writes_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDEOR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldtrsh.writes_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.Writes Forms.LoadStore.Ldtrsh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrImmPost.writes_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.Writes Forms.LoadStore.StrImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.writes_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMIN.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldra.writes_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.Writes Forms.LoadStore.Ldra.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.writes_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMINB.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
