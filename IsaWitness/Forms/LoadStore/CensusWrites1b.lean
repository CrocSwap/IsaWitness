/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.LoadStore.Table1
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section

theorem Forms.LoadStore.LdpPost.census_writes_ok :
    Forms.LoadStore.LdpPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrbImmPre.census_writes_ok :
    Forms.LoadStore.LdrbImmPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLR.census_writes_ok :
    Forms.LoadStore.Ordered.STLR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrswImmU.census_writes_ok :
    Forms.LoadStore.LdrswImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPRB.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrswImmPre.census_writes_ok :
    Forms.LoadStore.LdrswImmPre.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrReg.census_writes_ok :
    Forms.LoadStore.StrReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Atomic.LDSETP.census_writes_ok :
    Forms.LoadStore.Atomic.LDSETP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ld64b.census_writes_ok :
    Forms.LoadStore.Ld64b.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrhImmPre.census_writes_ok :
    Forms.LoadStore.LdrhImmPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrImmU.census_writes_ok :
    Forms.LoadStore.LdrImmU.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.LDAPURH.census_writes_ok :
    Forms.LoadStore.Ordered.LDAPURH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.CASB.census_writes_ok :
    Forms.LoadStore.Atomic.CASB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrhImmPre.census_writes_ok :
    Forms.LoadStore.StrhImmPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.St64bv0.census_writes_ok :
    Forms.LoadStore.St64bv0.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDCLRP.census_writes_ok :
    Forms.LoadStore.Atomic.LDCLRP.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdpswPost.census_writes_ok :
    Forms.LoadStore.LdpswPost.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLUR.census_writes_ok :
    Forms.LoadStore.Ordered.STLUR.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLLRB.census_writes_ok :
    Forms.LoadStore.Ordered.STLLRB.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.LoadStore.Ldursh.census_writes_ok :
    Forms.LoadStore.Ldursh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Sttrb.census_writes_ok :
    Forms.LoadStore.Sttrb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.PrfmReg.census_writes_ok :
    Forms.LoadStore.PrfmReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.StrImmPre.census_writes_ok :
    Forms.LoadStore.StrImmPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdpswPre.census_writes_ok :
    Forms.LoadStore.LdpswPre.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrswImmPost.census_writes_ok :
    Forms.LoadStore.LdrswImmPost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ldtrsw.census_writes_ok :
    Forms.LoadStore.Ldtrsw.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.St64b.census_writes_ok :
    Forms.LoadStore.St64b.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Atomic.LDADD.census_writes_ok :
    Forms.LoadStore.Atomic.LDADD.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.Ordered.STLRH.census_writes_ok :
    Forms.LoadStore.Ordered.STLRH.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.LoadStore.LdrhReg.census_writes_ok :
    Forms.LoadStore.LdrhReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

end
end IsaWitness.Forms.Impl
