module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Frames.Table

/-! Coalesced Frames facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ordered.STLLRH.framesOk :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.framesOk :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.framesOk :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrsbImmPre.framesOk :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLRB.framesOk :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sttrh.framesOk :
    Forms.LoadStore.Sttrh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhReg.framesOk :
    Forms.LoadStore.StrhReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbImmPost.framesOk :
    Forms.LoadStore.LdrbImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.framesOk :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrbReg.framesOk :
    Forms.LoadStore.StrbReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLR.framesOk :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLLR.framesOk :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Rprfm.framesOk :
    Forms.LoadStore.Rprfm.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDEORB.framesOk :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhImmPost.framesOk :
    Forms.LoadStore.StrhImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrshImmPost.framesOk :
    Forms.LoadStore.LdrshImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpPre.framesOk :
    Forms.LoadStore.LdpPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Exclusive.STLXP.framesOk :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.framesOk :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.framesOk :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDLARB.framesOk :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.SWPB.framesOk :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLURB.framesOk :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhImmU.framesOk :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Stur.framesOk :
    Forms.LoadStore.Stur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldur.framesOk :
    Forms.LoadStore.Ldur.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDSETB.framesOk :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtr.framesOk :
    Forms.LoadStore.Ldtr.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.framesOk :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpPost.framesOk :
    Forms.LoadStore.LdpPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrbImmPre.framesOk :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLR.framesOk :
    Forms.LoadStore.Ordered.STLR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswImmU.framesOk :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.framesOk :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswImmPre.framesOk :
    Forms.LoadStore.LdrswImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrReg.framesOk :
    Forms.LoadStore.StrReg.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Atomic.LDSETP.framesOk :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ld64b.framesOk :
    Forms.LoadStore.Ld64b.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhImmPre.framesOk :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrImmU.framesOk :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.framesOk :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.CASB.framesOk :
    Forms.LoadStore.Atomic.CASB.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrhImmPre.framesOk :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.St64bv0.framesOk :
    Forms.LoadStore.St64bv0.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDCLRP.framesOk :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpswPost.framesOk :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLUR.framesOk :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLLRB.framesOk :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs (·.FramesOK) := by
  fk_walk

fk_frame LdstKit.spe_frames

theorem Forms.LoadStore.Ldursh.framesOk :
    Forms.LoadStore.Ldursh.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Sttrb.framesOk :
    Forms.LoadStore.Sttrb.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.PrfmReg.framesOk :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.StrImmPre.framesOk :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdpswPre.framesOk :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrswImmPost.framesOk :
    Forms.LoadStore.LdrswImmPost.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ldtrsw.framesOk :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.St64b.framesOk :
    Forms.LoadStore.St64b.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Atomic.LDADD.framesOk :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.Ordered.STLRH.framesOk :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs (·.FramesOK) := by
  fk_walk

theorem Forms.LoadStore.LdrhReg.framesOk :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.FramesOK) := by
  fk_walk

end
end IsaWitness.Forms.Impl
