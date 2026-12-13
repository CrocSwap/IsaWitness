module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_calls.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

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

end
end IsaWitness.Forms.Impl
