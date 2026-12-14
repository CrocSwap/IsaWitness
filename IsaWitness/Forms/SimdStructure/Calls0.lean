module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Coalesced Calls facts (D907). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section
theorem Forms.SimdStructure.St4LanePost.calls_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St4LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St1Lane.calls_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs (·.Calls Forms.SimdStructure.St1Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St2MultiplePost.calls_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St2MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St1MultiplePost.calls_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St1MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St3.calls_ok :
    Forms.SimdStructure.St3.data.AllProgs (·.Calls Forms.SimdStructure.St3.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.calls_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld4ReplicatePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.calls_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld2ReplicatePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2LanePost.calls_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld2LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3Lane.calls_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs (·.Calls Forms.SimdStructure.Ld3Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3MultiplePost.calls_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld3MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2.calls_ok :
    Forms.SimdStructure.Ld2.data.AllProgs (·.Calls Forms.SimdStructure.Ld2.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St3Lane.calls_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs (·.Calls Forms.SimdStructure.St3Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St2LanePost.calls_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St2LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.calls_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld1ReplicatePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1Replicate.calls_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld1Replicate.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1Lane.calls_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs (·.Calls Forms.SimdStructure.Ld1Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2Replicate.calls_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld2Replicate.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4LanePost.calls_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld4LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.calls_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld3ReplicatePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4Replicate.calls_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld4Replicate.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St4Lane.calls_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs (·.Calls Forms.SimdStructure.St4Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St3MultiplePost.calls_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St3MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St1LanePost.calls_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St1LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St4MultiplePost.calls_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St4MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2Lane.calls_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs (·.Calls Forms.SimdStructure.Ld2Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4.calls_ok :
    Forms.SimdStructure.Ld4.data.AllProgs (·.Calls Forms.SimdStructure.Ld4.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St1.calls_ok :
    Forms.SimdStructure.St1.data.AllProgs (·.Calls Forms.SimdStructure.St1.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4Lane.calls_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs (·.Calls Forms.SimdStructure.Ld4Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St2.calls_ok :
    Forms.SimdStructure.St2.data.AllProgs (·.Calls Forms.SimdStructure.St2.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St2Lane.calls_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs (·.Calls Forms.SimdStructure.St2Lane.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St3LanePost.calls_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.St3LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.St4.calls_ok :
    Forms.SimdStructure.St4.data.AllProgs (·.Calls Forms.SimdStructure.St4.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1.calls_ok :
    Forms.SimdStructure.Ld1.data.AllProgs (·.Calls Forms.SimdStructure.Ld1.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld2MultiplePost.calls_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld2MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld4MultiplePost.calls_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld4MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3Replicate.calls_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld3Replicate.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1LanePost.calls_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld1LanePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3.calls_ok :
    Forms.SimdStructure.Ld3.data.AllProgs (·.Calls Forms.SimdStructure.Ld3.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld1MultiplePost.calls_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld1MultiplePost.data.calls) := by
  ck_walk

theorem Forms.SimdStructure.Ld3LanePost.calls_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.Calls Forms.SimdStructure.Ld3LanePost.data.calls) := by
  ck_walk

end
end IsaWitness.Forms.Impl
