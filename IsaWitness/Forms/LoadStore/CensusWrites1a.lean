/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.Ordered.STLLRH.census_writes_ok :
    Forms.LoadStore.Ordered.STLLRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPURSB.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPURSB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSMAXB.census_writes_ok :
    Forms.LoadStore.Atomic.LDSMAXB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrsbImmPre.census_writes_ok :
    Forms.LoadStore.LdrsbImmPre.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDCLRB.census_writes_ok :
    Forms.LoadStore.Atomic.LDCLRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Sttrh.census_writes_ok :
    Forms.LoadStore.Sttrh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrhReg.census_writes_ok :
    Forms.LoadStore.StrhReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrbImmPost.census_writes_ok :
    Forms.LoadStore.LdrbImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.LDAXRB.census_writes_ok :
    Forms.LoadStore.Exclusive.LDAXRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrbReg.census_writes_ok :
    Forms.LoadStore.StrbReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDCLR.census_writes_ok :
    Forms.LoadStore.Atomic.LDCLR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLLR.census_writes_ok :
    Forms.LoadStore.Ordered.STLLR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Rprfm.census_writes_ok :
    Forms.LoadStore.Rprfm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDEORB.census_writes_ok :
    Forms.LoadStore.Atomic.LDEORB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrhImmPost.census_writes_ok :
    Forms.LoadStore.StrhImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrshImmPost.census_writes_ok :
    Forms.LoadStore.LdrshImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdpPre.census_writes_ok :
    Forms.LoadStore.LdpPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Exclusive.STLXP.census_writes_ok :
    Forms.LoadStore.Exclusive.STLXP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSMAXH.census_writes_ok :
    Forms.LoadStore.Atomic.LDSMAXH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDUMINB.census_writes_ok :
    Forms.LoadStore.Atomic.LDUMINB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDLARB.census_writes_ok :
    Forms.LoadStore.Ordered.LDLARB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.SWPB.census_writes_ok :
    Forms.LoadStore.Atomic.SWPB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLURB.census_writes_ok :
    Forms.LoadStore.Ordered.STLURB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrhImmU.census_writes_ok :
    Forms.LoadStore.LdrhImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Stur.census_writes_ok :
    Forms.LoadStore.Stur.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldur.census_writes_ok :
    Forms.LoadStore.Ldur.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDSETB.census_writes_ok :
    Forms.LoadStore.Atomic.LDSETB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldtr.census_writes_ok :
    Forms.LoadStore.Ldtr.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPURB.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPURB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

end
end IsaWitness.Forms.Impl
