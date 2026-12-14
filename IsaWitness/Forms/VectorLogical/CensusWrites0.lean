/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.VectorLogical.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.VectorLogical.BicImm.census_writes_ok :
    Forms.VectorLogical.BicImm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Movi.census_writes_ok :
    Forms.VectorLogical.Movi.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Bsl.census_writes_ok :
    Forms.VectorLogical.Bsl.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Not.census_writes_ok :
    Forms.VectorLogical.Not.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Eor.census_writes_ok :
    Forms.VectorLogical.Eor.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Mvni.census_writes_ok :
    Forms.VectorLogical.Mvni.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.BicReg.census_writes_ok :
    Forms.VectorLogical.BicReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Orn.census_writes_ok :
    Forms.VectorLogical.Orn.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Bif.census_writes_ok :
    Forms.VectorLogical.Bif.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.Bit.census_writes_ok :
    Forms.VectorLogical.Bit.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.OrrReg.census_writes_ok :
    Forms.VectorLogical.OrrReg.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.And.census_writes_ok :
    Forms.VectorLogical.And.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.VectorLogical.FmovImmediate.census_writes_ok :
    Forms.VectorLogical.FmovImmediate.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.FmovHalfImmediate.census_writes_ok :
    Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.VectorLogical.OrrImm.census_writes_ok :
    Forms.VectorLogical.OrrImm.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
