/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Ldtrsb.census_writes_ok :
    Forms.LoadStore.Ldtrsb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDUMAXH.census_writes_ok :
    Forms.LoadStore.Atomic.LDUMAXH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.PrfmImm.census_writes_ok :
    Forms.LoadStore.PrfmImm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldurb.census_writes_ok :
    Forms.LoadStore.Ldurb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.St64bv.census_writes_ok :
    Forms.LoadStore.St64bv.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrbImmPost.census_writes_ok :
    Forms.LoadStore.StrbImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Stnp.census_writes_ok :
    Forms.LoadStore.Stnp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldursb.census_writes_ok :
    Forms.LoadStore.Ldursb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAR.census_writes_ok :
    Forms.LoadStore.Ordered.LDAR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDXP.census_writes_ok :
    Forms.LoadStore.Exclusive.LDXP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPRH.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STXRH.census_writes_ok :
    Forms.LoadStore.Exclusive.STXRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.StrImmU.census_writes_ok :
    Forms.LoadStore.StrImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDUMINH.census_writes_ok :
    Forms.LoadStore.Atomic.LDUMINH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrsbImmPost.census_writes_ok :
    Forms.LoadStore.LdrsbImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrbImmU.census_writes_ok :
    Forms.LoadStore.LdrbImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdpOffset.census_writes_ok :
    Forms.LoadStore.LdpOffset.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDXRB.census_writes_ok :
    Forms.LoadStore.Exclusive.LDXRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrswLit.census_writes_ok :
    Forms.LoadStore.LdrswLit.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrsbReg.census_writes_ok :
    Forms.LoadStore.LdrsbReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Sttr.census_writes_ok :
    Forms.LoadStore.Sttr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.CASH.census_writes_ok :
    Forms.LoadStore.Atomic.CASH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StpPre.census_writes_ok :
    Forms.LoadStore.StpPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDARH.census_writes_ok :
    Forms.LoadStore.Ordered.LDARH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Ordered.LDAPR.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.CAS.census_writes_ok :
    Forms.LoadStore.Atomic.CAS.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDARB.census_writes_ok :
    Forms.LoadStore.Ordered.LDARB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldurh.census_writes_ok :
    Forms.LoadStore.Ldurh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDADDB.census_writes_ok :
    Forms.LoadStore.Atomic.LDADDB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSET.census_writes_ok :
    Forms.LoadStore.Atomic.LDSET.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDLAR.census_writes_ok :
    Forms.LoadStore.Ordered.LDLAR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrhImmU.census_writes_ok :
    Forms.LoadStore.StrhImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StpPost.census_writes_ok :
    Forms.LoadStore.StpPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPURSW.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPURSW.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrsbImmU.census_writes_ok :
    Forms.LoadStore.LdrsbImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrshImmU.census_writes_ok :
    Forms.LoadStore.LdrshImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Ordered.STLURH.census_writes_ok :
    Forms.LoadStore.Ordered.STLURH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrReg.census_writes_ok :
    Forms.LoadStore.LdrReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrhImmPost.census_writes_ok :
    Forms.LoadStore.LdrhImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDAXRH.census_writes_ok :
    Forms.LoadStore.Exclusive.LDAXRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLRB.census_writes_ok :
    Forms.LoadStore.Ordered.STLRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrbImmU.census_writes_ok :
    Forms.LoadStore.StrbImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldnp.census_writes_ok :
    Forms.LoadStore.Ldnp.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDCLRH.census_writes_ok :
    Forms.LoadStore.Atomic.LDCLRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSMINH.census_writes_ok :
    Forms.LoadStore.Atomic.LDSMINH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrImmPre.census_writes_ok :
    Forms.LoadStore.LdrImmPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

end
end IsaWitness.Forms.Impl
