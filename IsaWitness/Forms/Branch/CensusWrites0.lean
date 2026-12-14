/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`censusLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.Branch.B.census_writes_ok :
    Forms.Branch.B.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.ERETA.census_writes_ok :
    Forms.Branch.ERETA.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.RETA.census_writes_ok :
    Forms.Branch.RETA.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BL.census_writes_ok :
    Forms.Branch.BL.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BLRA.census_writes_ok :
    Forms.Branch.BLRA.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.TBNZ.census_writes_ok :
    Forms.Branch.TBNZ.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.CBNZ.census_writes_ok :
    Forms.Branch.CBNZ.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.ERET.census_writes_ok :
    Forms.Branch.ERET.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BR.census_writes_ok :
    Forms.Branch.BR.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.CBZ.census_writes_ok :
    Forms.Branch.CBZ.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BCond.census_writes_ok :
    Forms.Branch.BCond.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.RET.census_writes_ok :
    Forms.Branch.RET.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk


theorem Forms.Branch.TBZ.census_writes_ok :
    Forms.Branch.TBZ.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.GCSB.census_writes_ok :
    Forms.Branch.GCSB.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BRA.census_writes_ok :
    Forms.Branch.BRA.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BTI.census_writes_ok :
    Forms.Branch.BTI.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BCCond.census_writes_ok :
    Forms.Branch.BCCond.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.DRPS.census_writes_ok :
    Forms.Branch.DRPS.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk

theorem Forms.Branch.BLR.census_writes_ok :
    Forms.Branch.BLR.data.AllProgs (·.Writes censusLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
