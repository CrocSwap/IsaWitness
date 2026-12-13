module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Calls.Table

/-! Call-kind facts (`calls_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_calls.py; cycle-design S3 V2). -/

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

end
end IsaWitness.Forms.Impl
