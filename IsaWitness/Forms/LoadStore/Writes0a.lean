module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.LoadStore.Ldtrsb.writes_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.Writes Forms.LoadStore.Ldtrsb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.writes_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMAXH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.PrfmImm.writes_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.Writes Forms.LoadStore.PrfmImm.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldurb.writes_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.Writes Forms.LoadStore.Ldurb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.St64bv.writes_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.Writes Forms.LoadStore.St64bv.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbImmPost.writes_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.StrbImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Stnp.writes_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.Writes Forms.LoadStore.Stnp.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldursb.writes_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.Writes Forms.LoadStore.Ldursb.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAR.writes_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXP.writes_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXP.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.writes_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.STXRH.writes_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.STXRH.data.writes) := by
  wk_walk


theorem Forms.LoadStore.StrImmU.writes_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.Writes Forms.LoadStore.StrImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.writes_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDUMINH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbImmPost.writes_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrsbImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrbImmU.writes_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrbImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdpOffset.writes_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.Writes Forms.LoadStore.LdpOffset.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.writes_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDXRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrswLit.writes_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.Writes Forms.LoadStore.LdrswLit.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbReg.writes_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.Writes Forms.LoadStore.LdrsbReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Sttr.writes_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.Writes Forms.LoadStore.Sttr.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.CASH.writes_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.CASH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StpPre.writes_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.Writes Forms.LoadStore.StpPre.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDARH.writes_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDARH.data.writes) := by
  wk_walk


theorem Forms.LoadStore.Ordered.LDAPR.writes_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.CAS.writes_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.Writes Forms.LoadStore.Atomic.CAS.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDARB.writes_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDARB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldurh.writes_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.Writes Forms.LoadStore.Ldurh.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDADDB.writes_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDADDB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSET.writes_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSET.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDLAR.writes_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDLAR.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrhImmU.writes_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.Writes Forms.LoadStore.StrhImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StpPost.writes_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.Writes Forms.LoadStore.StpPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.writes_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.LDAPURSW.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrsbImmU.writes_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrsbImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrshImmU.writes_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.Writes Forms.LoadStore.LdrshImmU.data.writes) := by
  wk_walk


theorem Forms.LoadStore.Ordered.STLURH.writes_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLURH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrReg.writes_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.Writes Forms.LoadStore.LdrReg.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrhImmPost.writes_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.Writes Forms.LoadStore.LdrhImmPost.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.writes_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Writes Forms.LoadStore.Exclusive.LDAXRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ordered.STLRB.writes_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Writes Forms.LoadStore.Ordered.STLRB.data.writes) := by
  wk_walk

theorem Forms.LoadStore.StrbImmU.writes_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.Writes Forms.LoadStore.StrbImmU.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Ldnp.writes_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.Writes Forms.LoadStore.Ldnp.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.writes_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDCLRH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.writes_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Writes Forms.LoadStore.Atomic.LDSMINH.data.writes) := by
  wk_walk

theorem Forms.LoadStore.LdrImmPre.writes_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.Writes Forms.LoadStore.LdrImmPre.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
