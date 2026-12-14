module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Frames.Table

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ldtrsb.framesOk :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.framesOk :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.PrfmImm.framesOk :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldurb.framesOk :
    Forms.LoadStore.Ldurb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.St64bv.framesOk :
    Forms.LoadStore.St64bv.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbImmPost.framesOk :
    Forms.LoadStore.StrbImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Stnp.framesOk :
    Forms.LoadStore.Stnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldursb.framesOk :
    Forms.LoadStore.Ldursb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAR.framesOk :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXP.framesOk :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.framesOk :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXRH.framesOk :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.StrImmU.framesOk :
    Forms.LoadStore.StrImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.framesOk :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbImmPost.framesOk :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbImmU.framesOk :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpOffset.framesOk :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.framesOk :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswLit.framesOk :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbReg.framesOk :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sttr.framesOk :
    Forms.LoadStore.Sttr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.CASH.framesOk :
    Forms.LoadStore.Atomic.CASH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StpPre.framesOk :
    Forms.LoadStore.StpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDARH.framesOk :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ordered.LDAPR.framesOk :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.CAS.framesOk :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDARB.framesOk :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldurh.framesOk :
    Forms.LoadStore.Ldurh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDADDB.framesOk :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSET.framesOk :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDLAR.framesOk :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhImmU.framesOk :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StpPost.framesOk :
    Forms.LoadStore.StpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.framesOk :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbImmU.framesOk :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshImmU.framesOk :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ordered.STLURH.framesOk :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrReg.framesOk :
    Forms.LoadStore.LdrReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhImmPost.framesOk :
    Forms.LoadStore.LdrhImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.framesOk :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLRB.framesOk :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbImmU.framesOk :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldnp.framesOk :
    Forms.LoadStore.Ldnp.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.framesOk :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.framesOk :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrImmPre.framesOk :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrImmPost.framesOk :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.framesOk :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ldursw.framesOk :
    Forms.LoadStore.Ldursw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StpOffset.framesOk :
    Forms.LoadStore.StpOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Prfum.framesOk :
    Forms.LoadStore.Prfum.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.framesOk :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.PrfmLit.framesOk :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.framesOk :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWP.framesOk :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.framesOk :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.framesOk :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.framesOk :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWPP.framesOk :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDXR.framesOk :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Atomic.LDADDH.framesOk :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshImmPre.framesOk :
    Forms.LoadStore.LdrshImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.framesOk :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrb.framesOk :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbImmPre.framesOk :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSETH.framesOk :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.framesOk :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.framesOk :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.framesOk :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshReg.framesOk :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.framesOk :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrLit.framesOk :
    Forms.LoadStore.LdrLit.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Atomic.LDEORH.framesOk :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sturh.framesOk :
    Forms.LoadStore.Sturh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswReg.framesOk :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrh.framesOk :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDLARH.framesOk :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXRB.framesOk :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sturb.framesOk :
    Forms.LoadStore.Sturb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbReg.framesOk :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXP.framesOk :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpswOffset.framesOk :
    Forms.LoadStore.LdpswOffset.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.framesOk :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXR.framesOk :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ordered.LDAPURSH.framesOk :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STXR.framesOk :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWPH.framesOk :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDEOR.framesOk :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrsh.framesOk :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrImmPost.framesOk :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.framesOk :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldra.framesOk :
    Forms.LoadStore.Ldra.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.framesOk :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
