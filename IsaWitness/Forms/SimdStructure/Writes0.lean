module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Coalesced write-footprint facts (`writes_ok`, D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.SimdStructure.St4LanePost.writes_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St4LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1Lane.writes_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St1Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St2MultiplePost.writes_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St2MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1MultiplePost.writes_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St1MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3.writes_ok :
    Forms.SimdStructure.St3.data.AllProgs (·.Writes Forms.SimdStructure.St3.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2LanePost.writes_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3Lane.writes_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3MultiplePost.writes_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2.writes_ok :
    Forms.SimdStructure.Ld2.data.AllProgs (·.Writes Forms.SimdStructure.Ld2.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3Lane.writes_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St3Lane.data.writes) := by
  wk_walk


theorem Forms.SimdStructure.St2LanePost.writes_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St2LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1Replicate.writes_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1Replicate.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1Lane.writes_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2Replicate.writes_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2Replicate.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4LanePost.writes_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4Replicate.writes_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4Replicate.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St4Lane.writes_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St4Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3MultiplePost.writes_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St3MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1LanePost.writes_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St1LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St4MultiplePost.writes_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St4MultiplePost.data.writes) := by
  wk_walk


theorem Forms.SimdStructure.Ld2Lane.writes_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4.writes_ok :
    Forms.SimdStructure.Ld4.data.AllProgs (·.Writes Forms.SimdStructure.Ld4.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1.writes_ok :
    Forms.SimdStructure.St1.data.AllProgs (·.Writes Forms.SimdStructure.St1.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4Lane.writes_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St2.writes_ok :
    Forms.SimdStructure.St2.data.AllProgs (·.Writes Forms.SimdStructure.St2.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St2Lane.writes_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St2Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3LanePost.writes_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St3LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St4.writes_ok :
    Forms.SimdStructure.St4.data.AllProgs (·.Writes Forms.SimdStructure.St4.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1.writes_ok :
    Forms.SimdStructure.Ld1.data.AllProgs (·.Writes Forms.SimdStructure.Ld1.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2MultiplePost.writes_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4MultiplePost.writes_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3Replicate.writes_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3Replicate.data.writes) := by
  wk_walk


theorem Forms.SimdStructure.Ld1LanePost.writes_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3.writes_ok :
    Forms.SimdStructure.Ld3.data.AllProgs (·.Writes Forms.SimdStructure.Ld3.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1MultiplePost.writes_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3LanePost.writes_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3LanePost.data.writes) := by
  wk_walk


end
end IsaWitness.Forms.Impl
