/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Writes.CensusWalk

/-! Coalesced census write-footprint facts (`s3DataLocs`, D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
public section
theorem Forms.SimdStructure.St4LanePost.census_writes_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St1Lane.census_writes_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St2MultiplePost.census_writes_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St1MultiplePost.census_writes_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St3.census_writes_ok :
    Forms.SimdStructure.St3.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.census_writes_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.census_writes_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld2LanePost.census_writes_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld3Lane.census_writes_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld3MultiplePost.census_writes_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld2.census_writes_ok :
    Forms.SimdStructure.Ld2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St3Lane.census_writes_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdStructure.St2LanePost.census_writes_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.census_writes_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld1Replicate.census_writes_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld1Lane.census_writes_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld2Replicate.census_writes_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld4LanePost.census_writes_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.census_writes_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld4Replicate.census_writes_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St4Lane.census_writes_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St3MultiplePost.census_writes_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St1LanePost.census_writes_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St4MultiplePost.census_writes_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdStructure.Ld2Lane.census_writes_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld4.census_writes_ok :
    Forms.SimdStructure.Ld4.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St1.census_writes_ok :
    Forms.SimdStructure.St1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld4Lane.census_writes_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St2.census_writes_ok :
    Forms.SimdStructure.St2.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St2Lane.census_writes_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St3LanePost.census_writes_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.St4.census_writes_ok :
    Forms.SimdStructure.St4.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld1.census_writes_ok :
    Forms.SimdStructure.Ld1.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld2MultiplePost.census_writes_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld4MultiplePost.census_writes_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld3Replicate.census_writes_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


theorem Forms.SimdStructure.Ld1LanePost.census_writes_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld3.census_writes_ok :
    Forms.SimdStructure.Ld3.data.AllProgs (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld1MultiplePost.census_writes_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk

theorem Forms.SimdStructure.Ld3LanePost.census_writes_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.Writes s3DataLocs) := by
  cwk_walk


end
end IsaWitness.Forms.Impl
