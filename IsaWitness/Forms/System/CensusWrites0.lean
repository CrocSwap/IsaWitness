/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.System.PacibHint.census_writes_ok :
    Forms.System.PacibHint.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Autib.census_writes_ok :
    Forms.System.Autib.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Wfe.census_writes_ok :
    Forms.System.Wfe.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Sev.census_writes_ok :
    Forms.System.Sev.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Udf.census_writes_ok :
    Forms.System.Udf.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Psb.census_writes_ok :
    Forms.System.Psb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Brk.census_writes_ok :
    Forms.System.Brk.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Isb.census_writes_ok :
    Forms.System.Isb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.PaciaHint.census_writes_ok :
    Forms.System.PaciaHint.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Hvc.census_writes_ok :
    Forms.System.Hvc.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Esb.census_writes_ok :
    Forms.System.Esb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Dgh.census_writes_ok :
    Forms.System.Dgh.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.System.Sevl.census_writes_ok :
    Forms.System.Sevl.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Tsb.census_writes_ok :
    Forms.System.Tsb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Smc.census_writes_ok :
    Forms.System.Smc.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Hlt.census_writes_ok :
    Forms.System.Hlt.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Yield.census_writes_ok :
    Forms.System.Yield.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Autia.census_writes_ok :
    Forms.System.Autia.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Svc.census_writes_ok :
    Forms.System.Svc.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Sb.census_writes_ok :
    Forms.System.Sb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Wfi.census_writes_ok :
    Forms.System.Wfi.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Chkfeat.census_writes_ok :
    Forms.System.Chkfeat.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Hint.census_writes_ok :
    Forms.System.Hint.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Nop.census_writes_ok :
    Forms.System.Nop.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.System.Csdb.census_writes_ok :
    Forms.System.Csdb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Clrbhb.census_writes_ok :
    Forms.System.Clrbhb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Dsb.census_writes_ok :
    Forms.System.Dsb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.Dmb.census_writes_ok :
    Forms.System.Dmb.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.DsbNxs.census_writes_ok :
    Forms.System.DsbNxs.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.System.XpacHint.census_writes_ok :
    Forms.System.XpacHint.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
