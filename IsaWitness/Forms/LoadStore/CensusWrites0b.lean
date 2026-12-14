/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.LoadStore.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.LdrImmPost.census_writes_ok :
    Forms.LoadStore.LdrImmPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STLXRH.census_writes_ok :
    Forms.LoadStore.Exclusive.STLXRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Ldursw.census_writes_ok :
    Forms.LoadStore.Ldursw.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StpOffset.census_writes_ok :
    Forms.LoadStore.StpOffset.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Prfum.census_writes_ok :
    Forms.LoadStore.Prfum.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDUMAX.census_writes_ok :
    Forms.LoadStore.Atomic.LDUMAX.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.PrfmLit.census_writes_ok :
    Forms.LoadStore.PrfmLit.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPUR.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPUR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.SWP.census_writes_ok :
    Forms.LoadStore.Atomic.SWP.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDAXP.census_writes_ok :
    Forms.LoadStore.Exclusive.LDAXP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDXRH.census_writes_ok :
    Forms.LoadStore.Exclusive.LDXRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDUMAXB.census_writes_ok :
    Forms.LoadStore.Atomic.LDUMAXB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.SWPP.census_writes_ok :
    Forms.LoadStore.Atomic.SWPP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDXR.census_writes_ok :
    Forms.LoadStore.Exclusive.LDXR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Atomic.LDADDH.census_writes_ok :
    Forms.LoadStore.Atomic.LDADDH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrshImmPre.census_writes_ok :
    Forms.LoadStore.LdrshImmPre.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STLXRB.census_writes_ok :
    Forms.LoadStore.Exclusive.STLXRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldtrb.census_writes_ok :
    Forms.LoadStore.Ldtrb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrbImmPre.census_writes_ok :
    Forms.LoadStore.StrbImmPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSETH.census_writes_ok :
    Forms.LoadStore.Atomic.LDSETH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDAXR.census_writes_ok :
    Forms.LoadStore.Exclusive.LDAXR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLR_WB.census_writes_ok :
    Forms.LoadStore.Ordered.STLR_WB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSMAX.census_writes_ok :
    Forms.LoadStore.Atomic.LDSMAX.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrshReg.census_writes_ok :
    Forms.LoadStore.LdrshReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSMIN.census_writes_ok :
    Forms.LoadStore.Atomic.LDSMIN.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrLit.census_writes_ok :
    Forms.LoadStore.LdrLit.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Atomic.LDEORH.census_writes_ok :
    Forms.LoadStore.Atomic.LDEORH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Sturh.census_writes_ok :
    Forms.LoadStore.Sturh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrswReg.census_writes_ok :
    Forms.LoadStore.LdrswReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldtrh.census_writes_ok :
    Forms.LoadStore.Ldtrh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDLARH.census_writes_ok :
    Forms.LoadStore.Ordered.LDLARH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STXRB.census_writes_ok :
    Forms.LoadStore.Exclusive.STXRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Sturb.census_writes_ok :
    Forms.LoadStore.Sturb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrbReg.census_writes_ok :
    Forms.LoadStore.LdrbReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STXP.census_writes_ok :
    Forms.LoadStore.Exclusive.STXP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdpswOffset.census_writes_ok :
    Forms.LoadStore.LdpswOffset.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPR_WB.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPR_WB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STLXR.census_writes_ok :
    Forms.LoadStore.Exclusive.STLXR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Ordered.LDAPURSH.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPURSH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STXR.census_writes_ok :
    Forms.LoadStore.Exclusive.STXR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.SWPH.census_writes_ok :
    Forms.LoadStore.Atomic.SWPH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDEOR.census_writes_ok :
    Forms.LoadStore.Atomic.LDEOR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldtrsh.census_writes_ok :
    Forms.LoadStore.Ldtrsh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrImmPost.census_writes_ok :
    Forms.LoadStore.StrImmPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDUMIN.census_writes_ok :
    Forms.LoadStore.Atomic.LDUMIN.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldra.census_writes_ok :
    Forms.LoadStore.Ldra.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSMINB.census_writes_ok :
    Forms.LoadStore.Atomic.LDSMINB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

end
end IsaWitness.Forms.Impl
