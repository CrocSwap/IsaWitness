module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Draws.Table

/-! Coalesced Draws facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.LoadStore.Ordered.STLLRH.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrsbImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLRB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sttrh.drawsSafe_ok :
    Forms.LoadStore.Sttrh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhReg.drawsSafe_ok :
    Forms.LoadStore.StrhReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.drawsSafe_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrbReg.drawsSafe_ok :
    Forms.LoadStore.StrbReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLR.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLLR.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Rprfm.drawsSafe_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDEORB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhImmPost.drawsSafe_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrshImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpPre.drawsSafe_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Exclusive.STLXP.drawsSafe_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDUMINB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDLARB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.SWPB.drawsSafe_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLURB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhImmU.drawsSafe_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Stur.drawsSafe_ok :
    Forms.LoadStore.Stur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldur.drawsSafe_ok :
    Forms.LoadStore.Ldur.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSETB.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtr.drawsSafe_ok :
    Forms.LoadStore.Ldtr.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpPost.drawsSafe_ok :
    Forms.LoadStore.LdpPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrbImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLR.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswImmU.drawsSafe_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPRB.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrReg.drawsSafe_ok :
    Forms.LoadStore.StrReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDSETP.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ld64b.drawsSafe_ok :
    Forms.LoadStore.Ld64b.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhImmPre.drawsSafe_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrImmU.drawsSafe_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.LDAPURH.drawsSafe_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.CASB.drawsSafe_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrhImmPre.drawsSafe_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.St64bv0.drawsSafe_ok :
    Forms.LoadStore.St64bv0.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDCLRP.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpswPost.drawsSafe_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLUR.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLLRB.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldursh.drawsSafe_ok :
    Forms.LoadStore.Ldursh.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Sttrb.drawsSafe_ok :
    Forms.LoadStore.Sttrb.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.PrfmReg.drawsSafe_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.StrImmPre.drawsSafe_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdpswPre.drawsSafe_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrswImmPost.drawsSafe_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ldtrsw.drawsSafe_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.St64b.drawsSafe_ok :
    Forms.LoadStore.St64b.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Atomic.LDADD.drawsSafe_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.Ordered.STLRH.drawsSafe_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.LoadStore.LdrhReg.drawsSafe_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
